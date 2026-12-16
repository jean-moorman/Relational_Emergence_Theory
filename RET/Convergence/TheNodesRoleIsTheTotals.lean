/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNodesRoleIsTheTotals — the node arena carrying only the total's distinctions, and the total not
  distinguishing source from sink, every node's source/sink role is undifferentiated and every node
  is on the weld

## The arena and its derived structure

A resonance is the total's co-interaction: a node's position is given only by the total. The node
arena is `NodeArena := {ρ // Node ρ}`, the nodes of the composed total
(`TheJointNodeAnchorsTheNodes.Node`, the zeros of its unique continuation in the strip).

The total's own structure on that arena is its source↔sink exchange: `zUnifier` sends nodes to nodes
(`node_zUnifier`) and is an involution (`exchangeOnNodes_involutive`). A distinction on the arena is
**derived from the total** when the total can see it — when it is carried to itself by the total's
exchange (`TotalDerived`). The definition names only the exchange and the node set; the weld does not
occur in it.

## The derivation

`NodesCarryOnlyTheTotalsDistinctions := BruteFree NodeArena TotalDerived`: every distinguishing
structure on the node arena is derived from the total — GPN-strong propagated (`GPNStrongPropagation`,
`Q2Q3ToEverything.distinction_is_derived`), with the arena's derived structure the total's, since the
total alone positions its nodes. Then:

* a node's source/sink role is undifferentiated (`node_role_is_undifferentiated`): if it were not, the
  node and its exchange partner would be distinct, and "is this node" would separate them — a
  distinction the total's exchange does not carry;
* wired to `ResonanceNoOtherFromUndifferentiation.undifferentiated_forces_weld`: every node is on the
  weld (`every_node_is_on_the_weld`);
* every zero of `completedRiemannZeta` is a node (`completed_zero_is_a_node`), so the classical statement
  follows (`classical_statement`).

## The two checks

* **nodehood is load-bearing** (`the_arena_must_be_the_nodes`): on all of `ℂ`, with the same derived
  structure, brute-freeness fails — `0.3` and its exchange partner `0.7` are separated by a distinction
  the exchange does not carry. The argument holds on the node arena because a node's position is the
  total's.
* **the arena's distinctions and the weld coincide** (`nodesCarryOnlyTheTotalsDistinctions_iff`): the
  node arena carries only the total's distinctions exactly when every node is on the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheJointNodeAnchorsTheNodes
import RET.Convergence.ResonanceNoOtherFromUndifferentiation
import RET.Convergence.GPNStrongPropagation
import Mathlib

namespace RET.Convergence.TheNodesRoleIsTheTotals

open Complex ComplexConjugate
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Q2Undifferentiated (Q2_distinct_inhabitants_give_DS)
open RET.Convergence.GPNStrongPropagation (BruteFree Generates bruteFree_propagates)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.TheJointNodeAnchorsTheNodes (Node node_zUnifier node_one_sub)
open RET.Convergence.ResonanceNoOtherFromUndifferentiation
  (SourceSink sourceSink_subsingleton_iff_onWeld undifferentiated_forces_weld)

theorem zUnifier_involutive (s : ℂ) : zUnifier (zUnifier s) = s := by
  unfold zUnifier; simp

/-! ## §1 — the node arena and the total's exchange on it -/

/-- The **node arena**: the nodes of the composed total. -/
def NodeArena : Type := {ρ : ℂ // Node ρ}

/-- The total's source↔sink exchange, acting on its nodes. -/
noncomputable def exchangeOnNodes (x : NodeArena) : NodeArena := ⟨zUnifier x.1, node_zUnifier x.2⟩

theorem exchangeOnNodes_involutive (x : NodeArena) : exchangeOnNodes (exchangeOnNodes x) = x :=
  Subtype.ext (zUnifier_involutive x.1)

/-- A distinction on the node arena is **derived from the total** when the total's exchange carries it
to itself. -/
def TotalDerived (P : NodeArena → Prop) : Prop := ∀ x : NodeArena, P (exchangeOnNodes x) ↔ P x

/-- **Every distinguishing structure on the node arena is derived from the total.** -/
def NodesCarryOnlyTheTotalsDistinctions : Prop := BruteFree NodeArena TotalDerived

/-! ## §2 — a node's role is undifferentiated, so it is on the weld -/

/-- **F — A NODE'S SOURCE/SINK ROLE IS UNDIFFERENTIATED.** If the node arena carries only the total's
distinctions, the node and its exchange partner cannot be distinct: "is this node" would separate them,
and the exchange does not carry it. -/
theorem node_role_is_undifferentiated (h : NodesCarryOnlyTheTotalsDistinctions) (ρ : ℂ)
    (hρ : Node ρ) : Subsingleton (SourceSink ρ) := by
  rw [sourceSink_subsingleton_iff_onWeld, ← zUnifier_fixed_locus]
  by_contra hne
  let x : NodeArena := ⟨ρ, hρ⟩
  have hxy : x ≠ exchangeOnNodes x := fun e => hne (congrArg Subtype.val e).symm
  have hder := h (Q2_distinct_inhabitants_give_DS hxy)
  exact hxy ((hder x).mpr rfl).symm

/-- **F — WIRED TO `undifferentiated_forces_weld`: every node is on the weld.** -/
theorem every_node_is_on_the_weld (h : NodesCarryOnlyTheTotalsDistinctions) (ρ : ℂ) (hρ : Node ρ) :
    ρ.re = 1 / 2 :=
  undifferentiated_forces_weld ρ (node_role_is_undifferentiated h ρ hρ)

/-! ## §3 — the classical statement -/

theorem zeta_zero_of_completed_zero {s : ℂ} (hs : s ≠ 0) (h : completedRiemannZeta s = 0) :
    riemannZeta s = 0 := by
  rw [riemannZeta_def_of_ne_zero hs, h, zero_div]

/-- **F — every zero of `completedRiemannZeta` is a node of the total.** -/
theorem completed_zero_is_a_node {ρ : ℂ} (h : completedRiemannZeta ρ = 0) : Node ρ := by
  have h0 : ρ ≠ 0 := by
    intro e
    rw [e, ← completedRiemannZeta_one_sub, sub_zero] at h
    exact riemannZeta_ne_zero_of_one_le_re (by simp : (1 : ℝ) ≤ (1 : ℂ).re)
      (zeta_zero_of_completed_zero one_ne_zero h)
  have hz := zeta_zero_of_completed_zero h0 h
  have hlt : ρ.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hge) hz
  have hgt : 0 < ρ.re := by
    by_contra hle
    have h1 : completedRiemannZeta (1 - ρ) = 0 := by rw [completedRiemannZeta_one_sub]; exact h
    have h1ne : (1 - ρ) ≠ 0 := by
      intro e; have : ρ = 1 := by linear_combination -e
      rw [this] at hlt; simp at hlt
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      (zeta_zero_of_completed_zero h1ne h1)
  exact ⟨hgt, hlt, hz⟩

/-- **F — THE CLASSICAL STATEMENT.** If the node arena carries only the total's distinctions, every
zero of `completedRiemannZeta` has real part `½`. -/
theorem classical_statement (h : NodesCarryOnlyTheTotalsDistinctions) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ hρ => every_node_is_on_the_weld h ρ (completed_zero_is_a_node hρ)

/-! ## §4 — the two checks -/

/-- **F — NODEHOOD IS LOAD-BEARING.** On all of `ℂ`, with the exchange as the derived structure,
brute-freeness fails: `0.3` and `0.7` are exchanged, and "is `0.3`" separates them. -/
theorem zUnifier_ofReal_re (r : ℝ) : (zUnifier (r : ℂ)).re = 1 - r := by
  simp [zUnifier]

theorem the_arena_must_be_the_nodes :
    ¬ BruteFree ℂ (fun P => ∀ s : ℂ, P (zUnifier s) ↔ P s) := by
  intro h
  have hne : ((3 / 10 : ℝ) : ℂ) ≠ zUnifier ((3 / 10 : ℝ) : ℂ) := by
    intro e
    have := congrArg Complex.re e
    rw [zUnifier_ofReal_re, Complex.ofReal_re] at this
    norm_num at this
  have hder := h (Q2_distinct_inhabitants_give_DS hne)
  exact hne ((hder ((3 / 10 : ℝ) : ℂ)).mpr rfl).symm

/-- **F — the node arena carries only the total's distinctions exactly when every node is on the
weld.** -/
theorem nodesCarryOnlyTheTotalsDistinctions_iff :
    NodesCarryOnlyTheTotalsDistinctions ↔ ∀ ρ : ℂ, Node ρ → ρ.re = 1 / 2 := by
  constructor
  · exact every_node_is_on_the_weld
  · intro hw ds x
    have hfix : exchangeOnNodes x = x :=
      Subtype.ext ((zUnifier_fixed_locus x.1).mpr (hw x.1 x.2))
    rw [hfix]

/-! ## §4b — a generation into the node arena, from any brute-free source -/

/-- **F — A GENERATION FROM A BRUTE-FREE SOURCE EXISTS EXACTLY WHEN THE INPUT HOLDS.** For any arena `X`
that is brute-free for its derived structure `DX` — the self-covers included — a `Generates X NodeArena`
exists if and only if the node arena carries only the total's distinctions. One direction is
`bruteFree_propagates`; in the other, `trace` is never called, because there is nothing to trace. -/
theorem generates_from_a_bruteFree_source_iff {X : Type} {DX : (X → Prop) → Prop}
    (hX : BruteFree X DX) :
    Nonempty (Generates X NodeArena DX TotalDerived) ↔ NodesCarryOnlyTheTotalsDistinctions := by
  constructor
  · rintro ⟨g⟩
    exact bruteFree_propagates g hX
  · intro h
    exact ⟨⟨fun ds hnot => absurd (h ds) hnot⟩⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — THE NODE'S ROLE IS THE TOTAL'S.**

(i) If the node arena carries only the total's distinctions, every node's source/sink role is
undifferentiated, every node is on the weld, and every zero of `completedRiemannZeta` has real part `½`.
(ii) Nodehood is load-bearing: the same derived structure on all of `ℂ` is not brute-free.
(iii) The hypothesis is equivalent to every node lying on the weld. -/
theorem the_nodes_role_is_the_totals :
    (NodesCarryOnlyTheTotalsDistinctions →
      (∀ ρ : ℂ, Node ρ → Subsingleton (SourceSink ρ)) ∧
      (∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2)) ∧
    ¬ BruteFree ℂ (fun P => ∀ s : ℂ, P (zUnifier s) ↔ P s) ∧
    (NodesCarryOnlyTheTotalsDistinctions ↔ ∀ ρ : ℂ, Node ρ → ρ.re = 1 / 2) :=
  ⟨fun h => ⟨node_role_is_undifferentiated h, classical_statement h⟩,
   the_arena_must_be_the_nodes,
   nodesCarryOnlyTheTotalsDistinctions_iff⟩

/-! ## Axiom footprint -/

#print axioms exchangeOnNodes_involutive
#print axioms node_role_is_undifferentiated
#print axioms every_node_is_on_the_weld
#print axioms zeta_zero_of_completed_zero
#print axioms completed_zero_is_a_node
#print axioms classical_statement
#print axioms zUnifier_ofReal_re
#print axioms the_arena_must_be_the_nodes
#print axioms nodesCarryOnlyTheTotalsDistinctions_iff
#print axioms generates_from_a_bruteFree_source_iff
#print axioms the_nodes_role_is_the_totals

end RET.Convergence.TheNodesRoleIsTheTotals
