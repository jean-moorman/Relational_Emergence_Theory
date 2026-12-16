/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTrinarysOnlyExchangeIsTheReversal — a relating's two ends admit exactly two permutations, so a
  relabelling of the vertices that carries every relating to a permutation of its ends is the identity
  or the exchange of the discrete and spectral poles; those two form Move 5's binary; and the
  permutation group of a bare three, with its transitive action, is not carried by the trinary

## What this refutes

`TrialityAsTrinaryS3` declares a type `Trinary` with three constructors and proves that
`Equiv.Perm Trinary` has six elements and acts transitively. Those are facts about a bare three. The
trinary is not a bare three: its vertices are carried to relatings by
`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.ends`, which is a bijection (`ends_bijective`), and a relating
is a pair of end values.

## The derivation

**A relating has two ends, and they admit two permutations.** The ends are indexed by the minimal
binary, and the permutation group of the minimal binary has exactly two elements, the identity and
Move 5's swap (`TheMinimalGroupLawIsTheReturn.perm_card`, `the_other_mode_is_unique`). So
`the_ends_admit_two_exchanges`. Permuting a relating's ends by the identity leaves it; by the swap it is
the shipped reversal `rev` (`permEnds_swap`).

**A symmetry of the relatings** is a relabelling `σ` of the vertices for which one permutation `τ` of
the ends carries every vertex's relating to its image's: `ends (σ v) = permEnds τ (ends v)`. Then

  > **`respects_iff`** — `σ` is a symmetry of the relatings iff `σ` is the identity or the exchange
  > `D ↔ S`.

derived rather than decided: `τ` is the identity or the swap, and `ends` is injective. The exchange fixes
the bridge and the ambient, whose relatings are the two closures `rev` fixes
(`rev_fixes_the_two_closures`), and it induces the shipped `dualScope` on the positions
(`the_exchange_induces_the_scope_dual`). The symmetries form a subgroup of order two
(`symmetries_card`), isomorphic to the minimal binary's own permutation group and to
`Multiplicative (ZMod 2)` (`symmetries_are_the_minimal_binary`).

## Why no transitive action survives

A permutation of the ends preserves a relating's degree up to sign (`permEnds_degree`), since reversal
negates it. The discrete pole's relating has degree `1` and the bridge's degree `0`. So no symmetry
carries the source to the mediator (`no_symmetry_carries_the_source_to_the_mediator`), there is no
symmetric three-cycle (`no_symmetric_three_cycle`), and the symmetries do not act transitively on the
three positions (`symmetries_are_not_transitive_on_the_positions`) — while the bare three positions have
six permutations (`the_bare_positions_have_six_permutations`).

## The step relation

No relabelling reverses the generator step relation (`the_step_relation_admits_no_reversal`, decided over
the twenty-four relabellings), so the exchange, which respects the relatings, is not a step reversal
(`the_exchange_is_not_a_step_reversal`). Adjacency and the step relation's rigidity, which need
`TheClosingFigureIsTheArenasOwn`, are stated downstream in `TheTrinarysExchangeAcrossTheThreeLayers`.

## What is proved (0-sorry, no `native_decide`)

The two permutations of a relating's ends and their action; the preservation of degree up to sign; the
characterisation of the symmetries of the relatings; the exchange's action on relatings, on the bridge
and ambient, and on scopes; the subgroup, its order and its isomorphisms; the failure of transitivity
and of any symmetric three-cycle; the six permutations of the bare positions; and that no relabelling
reverses the step relation.

No domain term occurs in any statement.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import RET.Philosophy.TheMinimalGroupLawIsTheReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ends rev cellDegree ends_bijective rev_fixes_the_two_closures ambientCell bridgeCell)
open RET.Philosophy.Move5MinimalBinary (MinimalBinary)
open RET.Philosophy.TheMinimalGroupLawIsTheReturn
  (swapPerm perm_card swapPerm_ne_one the_other_mode_is_unique)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep)

/-! ## §1 — a relating's two ends, and their permutations -/

/-- A relating's end values, indexed by the minimal binary: `false` the in-end, `true` the out-end. -/
def endValue (c : Cell) : MinimalBinary → Bool := fun i => if i then c.2 else c.1

/-- The relating with the given end values. -/
def ofEndValues (e : MinimalBinary → Bool) : Cell := (e false, e true)

/-- **F — a relating is its end values.** -/
theorem ofEndValues_endValue (c : Cell) : ofEndValues (endValue c) = c := by
  obtain ⟨a, b⟩ := c; rfl

/-- **Permuting a relating's ends.** -/
def permEnds (τ : Equiv.Perm MinimalBinary) (c : Cell) : Cell := ofEndValues (endValue c ∘ τ)

/-- **F — the identity leaves a relating.** -/
theorem permEnds_one (c : Cell) : permEnds 1 c = c := by
  obtain ⟨a, b⟩ := c; rfl

/-- **F — Move 5's swap reverses it.** Permuting the ends by the swap is the shipped reversal. -/
theorem permEnds_swap (c : Cell) : permEnds swapPerm c = rev c := by
  obtain ⟨a, b⟩ := c; rfl

/-- **F — A RELATING'S ENDS ADMIT EXACTLY TWO PERMUTATIONS.** The minimal binary's permutation group has
two elements, so a permutation is the identity or the one other mode, which is the swap. -/
theorem the_ends_admit_two_exchanges (τ : Equiv.Perm MinimalBinary) : τ = 1 ∨ τ = swapPerm := by
  by_cases h : τ = 1
  · exact Or.inl h
  · exact Or.inr (the_other_mode_is_unique perm_card h swapPerm_ne_one)

/-- **F — so permuting the ends leaves a relating or reverses it.** -/
theorem permEnds_is_id_or_rev (τ : Equiv.Perm MinimalBinary) :
    (∀ c, permEnds τ c = c) ∨ (∀ c, permEnds τ c = rev c) := by
  rcases the_ends_admit_two_exchanges τ with rfl | rfl
  · exact Or.inl permEnds_one
  · exact Or.inr permEnds_swap

/-- **F — reversal negates degree.** -/
theorem rev_degree (c : Cell) : cellDegree (rev c) = - cellDegree c := by
  obtain ⟨a, b⟩ := c; cases a <;> cases b <;> decide

/-- **F — PERMUTING THE ENDS PRESERVES DEGREE UP TO SIGN.** -/
theorem permEnds_degree (τ : Equiv.Perm MinimalBinary) (c : Cell) :
    cellDegree (permEnds τ c) = cellDegree c ∨ cellDegree (permEnds τ c) = - cellDegree c := by
  rcases permEnds_is_id_or_rev τ with h | h
  · exact Or.inl (by rw [h c])
  · exact Or.inr (by rw [h c, rev_degree])

/-! ## §2 — the symmetries of the relatings -/

/-- A relabelling **respects the relatings** when one permutation of the ends carries every vertex's
relating to its image's. -/
def RespectsRelatings (σ : Equiv.Perm Vertex) : Prop :=
  ∃ τ : Equiv.Perm MinimalBinary, ∀ v : Vertex, ends (σ v) = permEnds τ (ends v)

instance (σ : Equiv.Perm Vertex) : Decidable (RespectsRelatings σ) := by
  unfold RespectsRelatings; infer_instance

/-- The **exchange** of the discrete and spectral poles. -/
def trinaryExchange : Equiv.Perm Vertex := Equiv.swap Vertex.D Vertex.S

/-- **F — the exchange reverses every relating.** -/
theorem the_exchange_reverses_every_relating (v : Vertex) :
    ends (trinaryExchange v) = rev (ends v) := by
  cases v <;> decide

/-- **F — and it is Move 5's swap, acting on the ends.** -/
theorem the_exchange_is_the_swap_on_the_ends (v : Vertex) :
    ends (trinaryExchange v) = permEnds swapPerm (ends v) := by
  rw [permEnds_swap]; exact the_exchange_reverses_every_relating v

/-- **F — THE SYMMETRIES OF THE RELATINGS ARE THE IDENTITY AND THE EXCHANGE.** The permutation of the
ends is the identity or the swap; `ends` is injective; so the relabelling is the identity or the
exchange. -/
theorem respects_iff (σ : Equiv.Perm Vertex) :
    RespectsRelatings σ ↔ σ = 1 ∨ σ = trinaryExchange := by
  constructor
  · rintro ⟨τ, h⟩
    rcases permEnds_is_id_or_rev τ with hτ | hτ
    · left
      ext v
      exact ends_bijective.1 ((h v).trans (hτ _))
    · right
      ext v
      exact ends_bijective.1
        ((h v).trans ((hτ _).trans (the_exchange_reverses_every_relating v).symm))
  · rintro (rfl | rfl)
    · exact ⟨1, fun v => (permEnds_one _).symm⟩
    · exact ⟨swapPerm, the_exchange_is_the_swap_on_the_ends⟩

/-- **F — the exchange is not the identity.** -/
theorem the_exchange_is_not_the_identity : trinaryExchange ≠ 1 := by
  intro h
  have := congrArg (fun σ : Equiv.Perm Vertex => σ Vertex.D) h
  exact absurd this (by decide)

/-- **F — the exchange is its own inverse.** -/
theorem the_exchange_squares_to_one : trinaryExchange * trinaryExchange = 1 :=
  Equiv.swap_mul_self _ _

/-- **F — it swaps the poles and fixes the bridge and the ambient**, whose relatings are the two
closures reversal fixes. -/
theorem the_exchange_fixes_the_closures :
    trinaryExchange Vertex.D = Vertex.S ∧ trinaryExchange Vertex.S = Vertex.D ∧
    trinaryExchange Vertex.B = Vertex.B ∧ trinaryExchange Vertex.A = Vertex.A ∧
    rev (ends Vertex.B) = ends Vertex.B ∧ rev (ends Vertex.A) = ends Vertex.A := by
  refine ⟨by decide, by decide, by decide, by decide,
    (rev_fixes_the_two_closures _).mpr (Or.inr rfl), (rev_fixes_the_two_closures _).mpr (Or.inl rfl)⟩

open RET.Neuro.ScopeIsIndexedByTheVertex (scopeAt)
open RET.Neuro.DualScopeIsTheRegisterExchange (dualScope)

/-- **F — on the positions the exchange induces the shipped scope dual.** -/
theorem the_exchange_induces_the_scope_dual :
    ∀ v : Vertex, v ≠ Vertex.A → scopeAt (trinaryExchange v) = dualScope (scopeAt v) := by
  decide

/-! ## §3 — the symmetries form Move 5's binary -/

/-- The **symmetries of the relatings**, as a subgroup of the relabellings. -/
def symmetries : Subgroup (Equiv.Perm Vertex) where
  carrier := {σ | RespectsRelatings σ}
  one_mem' := (respects_iff 1).mpr (Or.inl rfl)
  mul_mem' := by
    intro a b ha hb
    show RespectsRelatings (a * b)
    rw [respects_iff]
    rcases (respects_iff a).mp ha with rfl | rfl <;>
      rcases (respects_iff b).mp hb with rfl | rfl
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl the_exchange_squares_to_one
  inv_mem' := by
    intro a ha
    show RespectsRelatings a⁻¹
    rw [respects_iff]
    rcases (respects_iff a).mp ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (Equiv.swap_inv _ _)

instance : DecidablePred (· ∈ symmetries) := fun σ =>
  inferInstanceAs (Decidable (RespectsRelatings σ))

/-- **F — membership is respecting the relatings.** -/
theorem mem_symmetries (σ : Equiv.Perm Vertex) : σ ∈ symmetries ↔ RespectsRelatings σ := Iff.rfl

/-- **F — THERE ARE EXACTLY TWO SYMMETRIES.** -/
theorem symmetries_card : Fintype.card symmetries = 2 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter (fun σ : Equiv.Perm Vertex => σ ∈ symmetries))
      = {1, trinaryExchange} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mem_symmetries]
    exact respects_iff σ
  rw [hfilter, Finset.card_pair (Ne.symm the_exchange_is_not_the_identity)]

/-- **F — THE SYMMETRIES ARE THE MINIMAL BINARY.** Isomorphic to its own permutation group, and to
`Multiplicative (ZMod 2)`, by the constructed group law at two. -/
theorem symmetries_are_the_minimal_binary :
    Nonempty (symmetries ≃* Equiv.Perm MinimalBinary) ∧
    Nonempty (symmetries ≃* Multiplicative (ZMod 2)) :=
  ⟨RET.Philosophy.TheMinimalGroupLawIsTheReturn.group_uniqueness_at_two_native symmetries_card,
   RET.Philosophy.TheMinimalGroupLawIsTheReturn.group_uniqueness_at_two symmetries_card⟩

/-! ## §4 — no transitive action, and no three-cycle -/

/-- **F — a symmetry preserves every relating's degree up to sign.** -/
theorem symmetry_preserves_degree_up_to_sign (σ : Equiv.Perm Vertex) (h : RespectsRelatings σ)
    (v : Vertex) :
    cellDegree (ends (σ v)) = cellDegree (ends v) ∨
      cellDegree (ends (σ v)) = - cellDegree (ends v) := by
  obtain ⟨τ, hτ⟩ := h
  rw [hτ v]
  exact permEnds_degree τ (ends v)

/-- **F — the source's relating has degree `1` and the mediator's degree `0`.** -/
theorem source_and_mediator_degrees :
    cellDegree (ends Vertex.D) = 1 ∧ cellDegree (ends Vertex.B) = 0 := by decide

/-- **F — NO SYMMETRY CARRIES THE SOURCE TO THE MEDIATOR.** Its degree would change from `±1` to `0`. -/
theorem no_symmetry_carries_the_source_to_the_mediator :
    ¬ ∃ σ : Equiv.Perm Vertex, RespectsRelatings σ ∧ σ Vertex.D = Vertex.B := by
  rintro ⟨σ, hσ, hDB⟩
  have hd := symmetry_preserves_degree_up_to_sign σ hσ Vertex.D
  rw [hDB, source_and_mediator_degrees.1, source_and_mediator_degrees.2] at hd
  rcases hd with h | h <;> exact absurd h (by decide)

/-- **F — so the symmetries do not act transitively on the three positions.** -/
theorem symmetries_are_not_transitive_on_the_positions :
    ¬ ∀ u v : Vertex, u ≠ Vertex.A → v ≠ Vertex.A →
      ∃ σ : Equiv.Perm Vertex, RespectsRelatings σ ∧ σ u = v := by
  intro h
  exact no_symmetry_carries_the_source_to_the_mediator (h Vertex.D Vertex.B (by decide) (by decide))

/-- **F — and there is no symmetric three-cycle.** -/
theorem no_symmetric_three_cycle :
    ¬ ∃ σ : Equiv.Perm Vertex, RespectsRelatings σ ∧
      σ Vertex.D = Vertex.B ∧ σ Vertex.B = Vertex.S ∧ σ Vertex.S = Vertex.D := by
  rintro ⟨σ, hσ, hDB, -, -⟩
  exact no_symmetry_carries_the_source_to_the_mediator ⟨σ, hσ, hDB⟩

/-- **F — the bare three positions have six permutations.** -/
theorem the_bare_positions_have_six_permutations :
    Fintype.card (Equiv.Perm {v : Vertex // v ≠ Vertex.A}) = 6 := by
  rw [Fintype.card_perm]
  decide

/-! ## §5 — the step relation -/

/-- **F — no relabelling reverses the generator step relation.** Decided over the twenty-four
relabellings. -/
theorem the_step_relation_admits_no_reversal :
    ¬ ∃ σ : Equiv.Perm Vertex, ∀ u v : Vertex, GenStep (σ u) (σ v) ↔ GenStep v u := by
  decide

/-- **F — so the exchange does not act on the step relation.** It respects the relatings and does not
reverse the steps. -/
theorem the_exchange_is_not_a_step_reversal :
    RespectsRelatings trinaryExchange ∧
    ¬ (∀ u v : Vertex, GenStep (trinaryExchange u) (trinaryExchange v) ↔ GenStep v u) :=
  ⟨(respects_iff _).mpr (Or.inr rfl),
   fun h => the_step_relation_admits_no_reversal ⟨trinaryExchange, h⟩⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the trinary's only exchange is the reversal.**

(i) A relating's ends admit exactly two permutations, the identity and Move 5's swap, which reverses it;
permuting the ends preserves degree up to sign.
(ii) A relabelling respecting the relatings is the identity or the exchange `D ↔ S`, which reverses every
relating, fixes the bridge and the ambient, and induces the scope dual on the positions.
(iii) Those two form a subgroup of order two, isomorphic to the minimal binary's permutation group and to
`Multiplicative (ZMod 2)`.
(iv) No symmetry carries the source to the mediator, so none acts transitively on the positions and none
is a three-cycle, while the bare positions have six permutations.
(v) No relabelling reverses the generator step relation. -/
theorem the_trinarys_only_exchange_is_the_reversal :
    (∀ τ : Equiv.Perm MinimalBinary, τ = 1 ∨ τ = swapPerm) ∧
    (∀ c : Cell, permEnds swapPerm c = rev c) ∧
    (∀ σ : Equiv.Perm Vertex, RespectsRelatings σ ↔ σ = 1 ∨ σ = trinaryExchange) ∧
    (∀ v : Vertex, ends (trinaryExchange v) = rev (ends v)) ∧
    (∀ v : Vertex, v ≠ Vertex.A → scopeAt (trinaryExchange v) = dualScope (scopeAt v)) ∧
    Fintype.card symmetries = 2 ∧
    Nonempty (symmetries ≃* Multiplicative (ZMod 2)) ∧
    (¬ ∃ σ : Equiv.Perm Vertex, RespectsRelatings σ ∧ σ Vertex.D = Vertex.B) ∧
    Fintype.card (Equiv.Perm {v : Vertex // v ≠ Vertex.A}) = 6 ∧
    (¬ ∃ σ : Equiv.Perm Vertex, ∀ u v : Vertex, GenStep (σ u) (σ v) ↔ GenStep v u) :=
  ⟨the_ends_admit_two_exchanges, permEnds_swap, respects_iff,
   the_exchange_reverses_every_relating, the_exchange_induces_the_scope_dual,
   symmetries_card, symmetries_are_the_minimal_binary.2,
   no_symmetry_carries_the_source_to_the_mediator, the_bare_positions_have_six_permutations,
   the_step_relation_admits_no_reversal⟩

/-! ## Axiom footprint -/

#print axioms ofEndValues_endValue
#print axioms permEnds_one
#print axioms permEnds_swap
#print axioms the_ends_admit_two_exchanges
#print axioms permEnds_is_id_or_rev
#print axioms rev_degree
#print axioms permEnds_degree
#print axioms the_exchange_reverses_every_relating
#print axioms the_exchange_is_the_swap_on_the_ends
#print axioms respects_iff
#print axioms the_exchange_is_not_the_identity
#print axioms the_exchange_squares_to_one
#print axioms the_exchange_fixes_the_closures
#print axioms the_exchange_induces_the_scope_dual
#print axioms mem_symmetries
#print axioms symmetries_card
#print axioms symmetries_are_the_minimal_binary
#print axioms symmetry_preserves_degree_up_to_sign
#print axioms source_and_mediator_degrees
#print axioms no_symmetry_carries_the_source_to_the_mediator
#print axioms symmetries_are_not_transitive_on_the_positions
#print axioms no_symmetric_three_cycle
#print axioms the_bare_positions_have_six_permutations
#print axioms the_step_relation_admits_no_reversal
#print axioms the_exchange_is_not_a_step_reversal
#print axioms the_trinarys_only_exchange_is_the_reversal

end RET.Convergence.TheTrinarysOnlyExchangeIsTheReversal
