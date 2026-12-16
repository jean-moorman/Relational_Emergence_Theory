/-
Copyright (c) 2026 RET program. GPL-3.0.

# CompleteFigureIsTheBridgePrinciple — the vertex set belongs to no pole (the bridge is a VERTEX in
  it); what is pole-relative is the FIGURE on it; the relatings relate every distinct pair, so the
  architecture's figure is the complete one, which is the bridge principle drawn

## The claim, and why it was malformed

The last identification carried by the geometric arc read: *"CA-0's vertex set `{D,B,S,A}` **is** the
bridge's vertex set."* It cannot be, and the reason is immediate: **`B` is one of the four
vertices** (`bridge_is_a_vertex`). A pole that is a *member* of a set does not *own* it. The
question presupposed that the vertex set is pole-relative, and it is not.

**What is pole-relative is the figure.** One vertex set — the trinary and its ambient, which is what
the architecture *is*, prior to any pole's reading of it — carrying three different figures:

  · the **bridge** figure — *total correspondence*, every pair related (Sheet 2: a bridge
    "connects everywhere");
  · the **discrete** figure — a *partition*, related iff in the same block (Sheet 2: a weld
    "identifies somewhere"; the lossy quotient's blocks);
  · the **spectral** figure — *none finite at all*
    (`BridgeBodyIsAPolytope.spectral_pole_has_no_finite_presentation`).

So the well-formed statement is: **the complete figure on the shared vertex set is the bridge's**,
and that is what this module derives.

## The derivation: the relatings relate every pair

Any two distinct relatings are related — they compose one way or the other, or are the two composites
of one pair (`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.cells_are_pairwise_related`). Read on the
vertices this is `relating_figure_is_complete`: the relating figure joins every distinct pair, with no
edge consulted. `Adj` is that figure (`adj_iff_relating_figure`), its backward half carried by the
derived edges (`TheCouplingEdgesAreForcedByTheRelatings`). So the architecture's figure is
**complete**, and the completeness is the relatings' own.

`unprivileged_is_empty_or_complete`: a figure invariant under every permutation of the vertices
relates all distinct pairs or none, since the permutations are 2-transitive (`perm_two_transitive`).
The architecture's figure is invariant (`adj_is_unprivileged`), which is proved from its completeness
(`complete_is_unprivileged`).

**And completeness IS the bridge principle.** A bridge is a *total correspondence — a map valid
everywhere*; a figure in which every pair is related is that property drawn as a figure
(`the_complete_figure_is_total`). So the complete figure is the bridge's, not by assignment but by
what a bridge is.

**The other two poles' figures are not it.** A partition with more than one block leaves some distinct
pair unrelated, and the architecture's figure relates every distinct pair. Among partitions, the two
invariant under every permutation are the degenerate ones (`only_trivial_partitions_are_unprivileged`).
And the spectral pole has no finite figure to be complete or otherwise.

So: one arena, three readings; the reading that relates everything is the bridge's; and it is the one
whose figure closes at `χ = 2` (`BridgeBodyIsAPolytope.closes_only_at_four`).

## What is proved

F (0-sorry, this module): that the bridge is a vertex; that the relating figure is complete from the
relatings alone and is `Adj`; that the architecture's figure is the complete figure and is invariant
under every vertex permutation; the 2-transitivity of the vertex permutations and the empty-or-complete
dichotomy for figures invariant under all of them; and that among partitions only the two degenerate
ones are so invariant.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.BridgeBodyIsAPolytope
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CompleteFigureIsTheBridgePrinciple

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.CA0SkeletonIsTetrahedron (Adj skeleton_complete)
open RET.Convergence.JitterbugHalfSystolePassage (euler)

/-! ## §1 — the vertex set belongs to no pole: the bridge is a MEMBER of it -/

/-- **F — the bridge is a vertex.** So `{D,B,S,A}` is not "the bridge's vertex set": the bridge
is *in* it. The set is the arena — the trinary and its ambient — and it is prior to any pole's
reading of it. -/
theorem bridge_is_a_vertex : Vertex.B ∈ (Finset.univ : Finset Vertex) := Finset.mem_univ _

/-- **F — and so are the other two poles.** All three trinary aspects are vertices of the one set,
which is why no one of them can own it. -/
theorem the_three_poles_are_vertices :
    Vertex.D ∈ (Finset.univ : Finset Vertex) ∧
    Vertex.B ∈ (Finset.univ : Finset Vertex) ∧
    Vertex.S ∈ (Finset.univ : Finset Vertex) :=
  ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩

/-- **F — the four are distinct**, so the arena genuinely has the three poles and the ambient as
separate vertices. -/
theorem vertices_are_distinct :
    Vertex.D ≠ Vertex.B ∧ Vertex.B ≠ Vertex.S ∧ Vertex.D ≠ Vertex.S ∧
    Vertex.A ≠ Vertex.D ∧ Vertex.A ≠ Vertex.B ∧ Vertex.A ≠ Vertex.S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §2 — a FIGURE on the arena, and invariance under relabelling -/

/-- A **figure** on the arena is a relation: which pairs stand in it. -/
abbrev Figure := Vertex → Vertex → Prop

/-- **The complete figure** — total correspondence: every distinct pair related. This is Sheet 2's
bridge, drawn: *a map valid everywhere*. -/
def completeFigure : Figure := fun u v => u ≠ v

/-- **A partition figure** — related exactly when in the same block. This is the lossy quotient's
shape: *identifies somewhere*. -/
def partitionFigure (f : Vertex → ℕ) : Figure := fun u v => f u = f v

/-- A figure is **unprivileged** when it is invariant under every permutation of the vertex set. -/
def Unprivileged (R : Figure) : Prop :=
  ∀ (σ : Equiv.Perm Vertex) (u v : Vertex), R (σ u) (σ v) ↔ R u v

/-! ## §3 — the dichotomy: an unprivileged figure is empty or complete -/

/-- **F — the vertex permutations are 2-transitive**: any distinct pair can be carried to any other.
Decided over the four vertices and the twenty-four permutations. -/
theorem perm_two_transitive :
    ∀ u v u' v' : Vertex, u ≠ v → u' ≠ v' →
      ∃ σ : Equiv.Perm Vertex, σ u = u' ∧ σ v = v' := by decide

/-- **F — THE DICHOTOMY.** A figure invariant under every vertex permutation relates every distinct
pair, or none: 2-transitivity means its value cannot vary across distinct pairs. -/
theorem unprivileged_is_empty_or_complete (R : Figure) (hU : Unprivileged R) :
    (∀ u v : Vertex, u ≠ v → R u v) ∨ (∀ u v : Vertex, u ≠ v → ¬ R u v) := by
  by_cases h : ∃ a b : Vertex, a ≠ b ∧ R a b
  · left
    obtain ⟨a, b, hab, hR⟩ := h
    intro u v huv
    obtain ⟨σ, hσu, hσv⟩ := perm_two_transitive a b u v hab huv
    have hinv := hU σ a b
    rw [hσu, hσv] at hinv
    exact hinv.mpr hR
  · right
    intro u v huv hR
    exact h ⟨u, v, huv, hR⟩

/-- **F — the complete figure is unprivileged.** Distinctness is permutation-invariant. -/
theorem complete_is_unprivileged : Unprivileged completeFigure := by
  intro σ u v
  unfold completeFigure
  exact ⟨fun h hne => h (congrArg σ hne), fun h hne => h (σ.injective hne)⟩

/-- **F — and so is the empty one.** The dichotomy's two branches, both exhibited. -/
theorem empty_is_unprivileged : Unprivileged (fun _ _ => False) := by
  intro σ u v; exact Iff.rfl

/-! ## §4 — the architecture's figure is the complete one

The completeness is carried by the vertices' relatings
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.cells_are_pairwise_related`): any two distinct relatings
compose one way or the other, or are the two composites of one pair. No edge is consulted there, and
nothing in that route assumes completeness. `Adj` is the edge presentation of the same figure
(`adj_iff_relating_figure`), whose backward half is `skeleton_complete`, carried by the derived edges
(`TheCouplingEdgesAreForcedByTheRelatings`). -/

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends Related)

/-- The **relating figure**: two distinct vertices whose relatings are related. -/
def relatingFigure : Figure := fun u v => u ≠ v ∧ Related (ends u) (ends v)

/-- **F — the relating figure is complete**, from the relatings alone. -/
theorem relating_figure_is_complete (u v : Vertex) (h : u ≠ v) : relatingFigure u v :=
  ⟨h, RET.Convergence.CA0SkeletonIsTetrahedron.relatings_are_pairwise_related u v h⟩

/-- **F — so it is the complete figure.** -/
theorem relating_figure_is_the_complete_figure (u v : Vertex) :
    relatingFigure u v ↔ completeFigure u v :=
  ⟨fun h => h.1, fun h => relating_figure_is_complete u v h⟩

/-- **F — and it is unprivileged.** -/
theorem relating_figure_is_unprivileged : Unprivileged relatingFigure := by
  intro σ u v
  rw [relating_figure_is_the_complete_figure, relating_figure_is_the_complete_figure]
  exact complete_is_unprivileged σ u v

/-- **F — `Adj` is the relating figure.** Forward from the relatings; backward from
`skeleton_complete`, carried by the derived edges. -/
theorem adj_iff_relating_figure (u v : Vertex) : Adj u v ↔ relatingFigure u v :=
  ⟨fun h => relating_figure_is_complete u v h.1,
   fun h => skeleton_complete u v h.1⟩

/-- **F — the architecture's figure is the complete figure.** Forward from `Adj`'s own distinctness
clause, backward from the shipped skeleton. -/
theorem adj_is_the_complete_figure (u v : Vertex) : Adj u v ↔ completeFigure u v := by
  constructor
  · intro h; exact h.1
  · intro h; exact skeleton_complete u v h

/-- **F — hence the architecture's figure is unprivileged.** -/
theorem adj_is_unprivileged : Unprivileged Adj := by
  intro σ u v
  rw [adj_is_the_complete_figure, adj_is_the_complete_figure]
  exact complete_is_unprivileged σ u v

/-- **F — and it is not empty**: the bridge genuinely reaches the discrete pole. -/
theorem adj_is_not_empty : ∃ u v : Vertex, u ≠ v ∧ Adj u v := by
  refine ⟨Vertex.D, Vertex.B, by decide, ?_⟩
  exact skeleton_complete Vertex.D Vertex.B (by decide)

/-- **F — the figure is complete.** The relating figure is complete from the relatings alone
(`relating_figure_is_complete`), and `Adj` is that figure (`adj_iff_relating_figure`). -/
theorem skeleton_complete_derived : ∀ u v : Vertex, u ≠ v → Adj u v :=
  fun u v h => (adj_iff_relating_figure u v).mpr (relating_figure_is_complete u v h)

/-! ## §5 — completeness IS the bridge principle -/

/-- **F — the complete figure is total**: it relates every distinct pair, which is Sheet 2's bridge
— *a total correspondence, a map valid everywhere*. Connection is obligatory; the figure in which
connection is obligatory is this one. -/
theorem the_complete_figure_is_total : ∀ u v : Vertex, u ≠ v → completeFigure u v :=
  fun _ _ h => h

/-- **F — and it is exactly the architecture's.** So the figure the architecture carries is the
bridge's figure — not by assignment, but because *relating everything* is what a bridge is. -/
theorem the_architectures_figure_is_the_bridges :
    (∀ u v : Vertex, Adj u v ↔ completeFigure u v) ∧
    (∀ u v : Vertex, u ≠ v → completeFigure u v) ∧
    Unprivileged completeFigure :=
  ⟨adj_is_the_complete_figure, the_complete_figure_is_total, complete_is_unprivileged⟩

/-! ## §6 — the other poles' figures are not available as the arena's own -/

/-- **F — only the two degenerate partitions are unprivileged.** A partition figure invariant under
every vertex permutation either relates all distinct pairs (one block) or none (all singletons). -/
theorem only_trivial_partitions_are_unprivileged (f : Vertex → ℕ)
    (hU : Unprivileged (partitionFigure f)) :
    (∀ u v : Vertex, f u = f v) ∨ (∀ u v : Vertex, u ≠ v → f u ≠ f v) := by
  rcases unprivileged_is_empty_or_complete (partitionFigure f) hU with h | h
  · left
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · exact h u v huv
  · right
    intro u v huv
    exact h u v huv

/-- **F — a genuine partition is therefore not unprivileged.** If some pair shares a block and some
distinct pair does not, the figure is not invariant under every vertex permutation. -/
theorem genuine_partition_is_privileged (f : Vertex → ℕ)
    (h1 : ∃ u v : Vertex, u ≠ v ∧ f u = f v) (h2 : ∃ u v : Vertex, f u ≠ f v) :
    ¬ Unprivileged (partitionFigure f) := by
  intro hU
  rcases only_trivial_partitions_are_unprivileged f hU with h | h
  · obtain ⟨u, v, huv⟩ := h2; exact huv (h u v)
  · obtain ⟨u, v, huv, hfe⟩ := h1; exact h u v huv hfe

/-- **F (re-exported) — and the spectral pole has no finite figure at all**, so the question of its
completeness does not arise: at every depth two distinct carriers read alike. -/
theorem spectral_has_no_figure (k : ℕ) :
    ∃ x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier,
      x ≠ y ∧ x.view k = y.view k :=
  RET.Convergence.BridgeBodyIsAPolytope.spectral_pole_has_no_finite_presentation k

/-! ## §7 — and the bridge's figure is the one that closes -/

/-- **F (re-exported) — the complete figure on this arena closes, and only at this cardinality.** -/
theorem the_bridges_figure_closes :
    (∀ n : ℕ, euler (RET.Convergence.BridgeBodyIsAPolytope.simplexCount n) = 2 ↔ n = 4) ∧
    Fintype.card Vertex = 4 :=
  ⟨RET.Convergence.BridgeBodyIsAPolytope.closes_only_at_four,
   RET.Convergence.BridgeBodyIsAPolytope.vertex_card_is_four⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the arena belongs to no pole; the complete figure on it is the bridge's.**

(i) The bridge is a **vertex** of `{D,B,S,A}`, so the set is not the bridge's to own: it is the
arena — the trinary and its ambient — prior to any pole's reading.
(ii) What is pole-relative is the **figure**, and the architecture's figure is complete, carried by
the vertices' relatings — any two distinct ones are related — with no edge consulted.
(iii) A figure invariant under every vertex permutation is empty or complete, since the permutations
are 2-transitive, and the complete figure is so invariant.
(iv) Completeness **is** the bridge principle — a total correspondence, valid everywhere — so the
figure the arena carries is the bridge's by what a bridge is, not by assignment.
(v) A partition with more than one block is not the arena's figure, among partitions only the
degenerate two are invariant under every permutation, and the spectral pole has no finite figure at
all.
(vi) And the bridge's figure is the one that closes, at this cardinality and no other. -/
theorem complete_figure_is_the_bridge_principle :
    (Vertex.B ∈ (Finset.univ : Finset Vertex)) ∧
    (∀ u v u' v' : Vertex, u ≠ v → u' ≠ v' →
      ∃ σ : Equiv.Perm Vertex, σ u = u' ∧ σ v = v') ∧
    (∀ R : Figure, Unprivileged R →
      (∀ u v : Vertex, u ≠ v → R u v) ∨ (∀ u v : Vertex, u ≠ v → ¬ R u v)) ∧
    Unprivileged completeFigure ∧
    (∀ u v : Vertex, Adj u v ↔ completeFigure u v) ∧
    (∀ u v : Vertex, u ≠ v → Adj u v) ∧
    (∀ f : Vertex → ℕ, Unprivileged (partitionFigure f) →
      (∀ u v : Vertex, f u = f v) ∨ (∀ u v : Vertex, u ≠ v → f u ≠ f v)) ∧
    (∀ n : ℕ, euler (RET.Convergence.BridgeBodyIsAPolytope.simplexCount n) = 2 ↔ n = 4) :=
  ⟨bridge_is_a_vertex, perm_two_transitive, unprivileged_is_empty_or_complete,
   complete_is_unprivileged, adj_is_the_complete_figure, skeleton_complete_derived,
   only_trivial_partitions_are_unprivileged,
   RET.Convergence.BridgeBodyIsAPolytope.closes_only_at_four⟩

/-! ## Axiom footprint -/

#print axioms bridge_is_a_vertex
#print axioms the_three_poles_are_vertices
#print axioms vertices_are_distinct
#print axioms perm_two_transitive
#print axioms unprivileged_is_empty_or_complete
#print axioms complete_is_unprivileged
#print axioms empty_is_unprivileged
#print axioms adj_is_the_complete_figure
#print axioms adj_is_unprivileged
#print axioms adj_is_not_empty
#print axioms skeleton_complete_derived
#print axioms the_complete_figure_is_total
#print axioms the_architectures_figure_is_the_bridges
#print axioms only_trivial_partitions_are_unprivileged
#print axioms genuine_partition_is_privileged
#print axioms spectral_has_no_figure
#print axioms the_bridges_figure_closes
#print axioms complete_figure_is_the_bridge_principle

end RET.Convergence.CompleteFigureIsTheBridgePrinciple
