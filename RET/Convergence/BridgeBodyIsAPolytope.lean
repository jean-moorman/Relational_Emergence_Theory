/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeBodyIsAPolytope — the bridge's body is a polytope because the trinary-plus-ambient
  vertex set is complete and the complete figure CLOSES at exactly that cardinality: `χ = 2` holds
  at `3 + 1` and at no other vertex count

## ⚠ RENAMED 2026-09-05 from `BridgePoleIsAPolytope` — the bridge is not a pole

The old name asserted what two shipped theorems refute.
`IRCVertexSelfRelations.the_bridge_is_neither_pole` and
`TheIonicFourAreSeparated.bridge_is_neither_pole` prove that each pole fixes a point the bridge does
not, strictly in both directions; `bridge_is_both_poles` gives the positive form — the bridge is
fixed exactly where **both** poles are, so it is their intersection, not an end. A pole is an end of
a binary, and the exchange **swaps the two ends and fixes the bridge**
(`dualScope_swaps_the_poles`, `dualScope_fixes_only_the_bridge`,
`DeckLegsCarryTheTwoScopes.the_fixed_scope_is_neither_leg`). `MutualForcingNoSelfMediation` says it
from the other side: the mediator is precisely what neither register hosts.

`bridge_pole_is_a_polytope` is renamed `bridge_body_is_a_polytope` with it, and the prose throughout
now says *the bridge* where it said *the bridge pole*. A further name was corrected at the same
time — `GeometricClosureCapstone.the_bridge_pole` → `the_bridge_body`.

**A name is not kernel-checked**, which is why this one stood beside the theorems refuting it, and
why it propagated into readers' prose. It is the same failure mode as a stale docstring (trap 5),
one level up: the module's *title* carried a claim nothing checked.

## The derivation

The last carried identification of the geometric arc was *that the bridge's realization is a
polytope at all* — the precision-scope ↔ geometric-type correspondence fixed the **face** (the pole
is self-dual, `BridgeIsTheSelfDualBody`) but polytope-hood itself was read off Sheet 3 rather than
derived. It is derived here, and nothing geometric is assumed.

**Strip "polytope" to what it certifies.** Not "a solid": a **finite cell complex that closes**. The
closure condition is the Euler relation `V − E + F = 2` — already the substrate's own invariant
(`JitterbugHalfSystolePassage.euler`, `platonic_euler`, `flexRule_euler`). So "is the pole a
polytope?" is the question *does the pole's figure close?*, which is arithmetic.

**The vertex set is forced, and it is `3 + 1`.** The trinary has three aspects and carries its
ambient as the fourth — the standing 3+1 (Sheet 3). CA-0's own vertex set is exactly that,
`{D, B, S, A}` (`vertex_card_is_four`), and the architecture's underlying simple graph is **complete**
(`CA0SkeletonIsTetrahedron.skeleton_complete`) because connection is obligatory: a disconnected pair
would be brute structure. So the figure on the pole's vertex set is the **complete** one.

**And the complete figure closes at exactly that cardinality.** Writing `simplexCount n` for the
complete figure on `n` vertices — `V = C(n,1)`, `E = C(n,2)`, `F = C(n,3)` — the Euler characteristic
runs

  > `n` : 0 1 2 3 **4** 5 6 7 …
  > `χ` : 0 1 1 1 **2** 5 11 21 …

and `χ = 2` holds **only** at `n = 4` (`closes_only_at_four`). Three vertices — the trinary without
its ambient — give `χ = 1`: the figure does **not** close (`trinary_alone_does_not_close`). Five give
`χ = 5`: it overshoots. So the ambient is not decoration on the trinary; **it is what makes the
trinary's figure close**, and the closing cardinality is unique.

**The same cardinality gives the self-duality, by a second route.** `C(4,1) = C(4,3)` — vertices and
2-cells are equinumerous because `1` and `3` are complementary in `4` — so the closing figure is
self-dual (`simplex_four_selfDual`), converging with `BridgeIsTheSelfDualBody`'s mediator route
(Principle 4: two independent routes, one object).

**The other two poles get their types from the same question, and they are not polytopes.**

  · **discrete — lossy, so its fibre is an infinite lattice.** `Int.fract` identifies `x` with every
    `x + n` (`discrete_fibre_is_a_lattice`), so the forgotten structure is `ℤ`-indexed and infinite:
    no finite closed figure.
  · **spectral — no finite presentation at all.** `spectral_no_finite_exact`: no finite rung
    determines the content. So there is nothing finite to close, and *"looking for a canonical
    spectral solid is a category error"* is a theorem rather than a slogan
    (`spectral_pole_has_no_finite_presentation`).

So the trichotomy is one question asked three times — *does a finite reading determine the content,
and faithfully?* — and the bridge is the only pole whose answer yields a closed finite figure.

## Honest scope

F (0-sorry, this module): the complete-figure counts; that `χ = 2` characterises `n = 4` among **all**
vertex counts; that the trinary alone does not close and five overshoots; the self-duality of the
closing figure and its agreement with the shipped tetrahedron; the infinitude of the discrete fibre;
and the spectral pole's lack of any finite exact presentation.

IDENTIFIED (named, and it is now the only one left on this leg): that CA-0's vertex set `{D,B,S,A}`
**is** the bridge's vertex set — i.e. that the bridge's figure is the architecture's own skeleton
rather than some other 4-element set. `CA0SkeletonIsTetrahedron` derives that the architecture's
skeleton is the tetrahedron; that the *pole* carries that skeleton is the standing trinary reading.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.BridgeIsTheSelfDualBody
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.BridgeBodyIsAPolytope

open RET.Convergence.JitterbugHalfSystolePassage
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)

/-! ## §1 — the vertex set is the trinary plus its ambient -/

/-- **F — CA-0's vertex set has four elements**: the three trinary aspects `D`, `B`, `S` and the
ambient `A`. The standing 3+1. -/
theorem vertex_card_is_four : Fintype.card Vertex = 4 := by decide

/-- **F — three of them are the trinary, one is the ambient.** The split is exhibited, so "3+1" is
a statement about this vertex set and not a slogan attached to it. -/
theorem vertex_split :
    (Finset.univ.filter fun v : Vertex => v ≠ Vertex.A).card = 3 ∧
    (Finset.univ.filter fun v : Vertex => v = Vertex.A).card = 1 := by
  constructor <;> decide

/-- **F (re-exported) — and the figure on them is COMPLETE.** Every pair of distinct vertices is
adjacent: connection is obligatory, so no pair is left unjoined. -/
theorem the_figure_is_complete : ∀ u v : Vertex, u ≠ v → RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v :=
  RET.Convergence.CA0SkeletonIsTetrahedron.skeleton_complete

/-! ## §2 — the complete figure on `n` vertices -/

/-- The **complete figure on `n` vertices**: every vertex, every pair an edge, every triple a
2-cell. No choice enters — completeness is the bridge principle, and the counts are what
completeness means. -/
def simplexCount (n : ℕ) : PolyCount := ⟨n.choose 1, n.choose 2, n.choose 3⟩

/-- **F — at `3 + 1` it is the tetrahedron**, welded to the shipped Platonic inventory. -/
theorem simplex_four_is_tetra : simplexCount 4 = Platonic.tetra.count := by decide

/-- **F — its vertex count is `n`.** -/
theorem simplex_V (n : ℕ) : (simplexCount n).V = n := Nat.choose_one_right n

/-! ## §3 — IT CLOSES, AND ONLY AT `3 + 1` -/

/-- **F — the closing relation at four vertices**: `4 − 6 + 4 = 2`. -/
theorem simplex_four_closes : euler (simplexCount 4) = 2 := by decide

/-- **F — the trinary ALONE does not close.** Three vertices give `3 − 3 + 1 = 1`. The ambient is
not decoration on the trinary: without it the figure fails to close. -/
theorem trinary_alone_does_not_close : euler (simplexCount 3) = 1 := by decide

/-- **F — and one more overshoots.** Five vertices give `5 − 10 + 10 = 5`. -/
theorem five_overshoots : euler (simplexCount 5) = 5 := by decide

/-- **F — below five, the figure never reaches `2` except at four.** -/
theorem euler_small (n : ℕ) (h : n ≤ 4) : euler (simplexCount n) = 2 ↔ n = 4 := by
  interval_cases n <;> exact ⟨by decide, by decide⟩

/-- **F — from five vertices on, 2-cells outnumber edges.** `3·C(n,3) = C(n,2)·(n−2)` and `n−2 ≥ 3`,
so the figure's face count overtakes its edge count and never falls back. -/
theorem faces_overtake_edges {n : ℕ} (h : 5 ≤ n) : n.choose 2 ≤ n.choose 3 := by
  have key : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
  have h3 : 3 ≤ n - 2 := by omega
  have hmul : n.choose 2 * 3 ≤ n.choose 2 * (n - 2) := Nat.mul_le_mul_left _ h3
  omega

/-- **F — so from five vertices on the characteristic is at least `n`**, hence never `2`. -/
theorem euler_large {n : ℕ} (h : 5 ≤ n) : (n : ℤ) ≤ euler (simplexCount n) := by
  have hc := faces_overtake_edges h
  have hV := simplex_V n
  unfold euler simplexCount
  simp only []
  have : ((n.choose 2 : ℕ) : ℤ) ≤ ((n.choose 3 : ℕ) : ℤ) := Int.ofNat_le.mpr hc
  have hn : ((n.choose 1 : ℕ) : ℤ) = (n : ℤ) := by
    rw [Nat.choose_one_right]
  omega

/-- **F — THE CLOSING CARDINALITY IS UNIQUE: `χ = 2` exactly at `3 + 1`.** Over **every** vertex
count, the complete figure closes at four and at no other. The ambient is what makes the trinary's
figure a polytope, and the cardinality that does it is forced. -/
theorem closes_only_at_four (n : ℕ) : euler (simplexCount n) = 2 ↔ n = 4 := by
  by_cases h : n ≤ 4
  · exact euler_small n h
  · have h5 : 5 ≤ n := by omega
    constructor
    · intro he
      have := euler_large h5
      omega
    · intro hn; omega

/-! ## §4 — and the closing figure is SELF-DUAL, by the same cardinality -/

/-- **F — vertices and 2-cells are equinumerous at four**, because `1` and `3` are complementary in
`4`. This is the combinatorial reason the closing figure is its own dual. -/
theorem complementary_at_four : Nat.choose 4 1 = Nat.choose 4 3 := by decide

/-- **F — so the closing figure is self-dual.** -/
theorem simplex_four_selfDual : SelfDual (simplexCount 4) := by decide

/-- **F — converging with the mediator route.** `BridgeIsTheSelfDualBody` reaches the self-dual body
by showing the bridge is the discrete–spectral pair's mediator and a mediator is the fixed point of
its pair's exchange. This module reaches the same body by closure and complementarity. Two
independent routes, one object (Principle 4). -/
theorem two_routes_one_body :
    SelfDual (simplexCount 4) ∧
    simplexCount 4 = Platonic.tetra.count ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨simplex_four_selfDual, simplex_four_is_tetra,
   RET.Convergence.BridgeIsTheSelfDualBody.duality_fixed_point_unique⟩

/-! ## §5 — the other two poles are NOT polytopes, for stated reasons -/

/-- **F — the discrete pole's fibre is an infinite lattice.** The lossy quotient identifies `x` with
`x + n` for **every** integer `n`, so what it forgets is `ℤ`-indexed: there is no finite figure here
to close. -/
theorem discrete_fibre_is_a_lattice (x : ℝ) (n : ℤ) : Int.fract (x + n) = Int.fract x :=
  Int.fract_add_intCast x n

/-- **F — and the identification is genuine at every step**, so the fibre is not a point. -/
theorem discrete_fibre_is_nontrivial (x : ℝ) : Int.fract (x + 1) = Int.fract x ∧ x + 1 ≠ x :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.discrete_undetermines x

/-- **F — the spectral pole has NO finite exact presentation.** At every depth there are two
distinct carriers that read alike, so no finite figure determines the content — and therefore there
is nothing finite to close. *"Looking for a canonical spectral solid is a category error"* is this
theorem, not a slogan. -/
theorem spectral_pole_has_no_finite_presentation (k : ℕ) :
    ∃ x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier,
      x ≠ y ∧ x.view k = y.view k :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_no_finite_exact k

/-- **F — while the whole family does determine it.** The spectral content is carried by the family
of readings and by no member of it: a limit, not a figure. -/
theorem spectral_needs_the_whole_family
    (x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier)
    (h : ∀ k, x.view k = y.view k) : x = y :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_determined_by_the_whole x y h

/-- **F — and the bridge, by contrast, reaches its value exactly from finite data.** The one pole
with a finite faithful presentation, hence the one whose figure can close. -/
theorem bridge_is_finite_exact {n : ℕ} (d : Fin n → ℂ) :
    RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.bridgeValue d
      = ∏ k, RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.spiralRead (d k) :=
  RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.bridge_finite_exact d

/-! ## §6 — capstone -/

/-- **F (capstone) — the bridge's body is a polytope, and the cardinality that makes it one is
forced.**

(i) The pole's vertex set is the trinary plus its ambient — four elements, three of them the
trinary — and the figure on them is complete, because connection is obligatory.
(ii) A polytope is a finite figure that **closes**, and closure is `χ = 2`. The complete figure on
`n` vertices closes **only** at `n = 4`: the trinary alone gives `χ = 1` and does not close, five
gives `χ = 5` and overshoots. **The ambient is what makes the trinary's figure close.**
(iii) The same cardinality makes it self-dual, since `1` and `3` are complementary in `4` — a second
route to the body that `BridgeIsTheSelfDualBody` reaches through mediation.
(iv) Neither other pole is a polytope, and each for its own stated reason: the discrete pole's fibre
is `ℤ`-indexed and infinite, and the spectral pole has no finite exact presentation at any depth. -/
theorem bridge_body_is_a_polytope :
    (Fintype.card Vertex = 4) ∧
    ((Finset.univ.filter fun v : Vertex => v ≠ Vertex.A).card = 3) ∧
    (∀ u v : Vertex, u ≠ v → RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v) ∧
    (∀ n : ℕ, euler (simplexCount n) = 2 ↔ n = 4) ∧
    (euler (simplexCount 3) = 1 ∧ euler (simplexCount 5) = 5) ∧
    (simplexCount 4 = Platonic.tetra.count ∧ SelfDual (simplexCount 4)) ∧
    (∀ (x : ℝ) (n : ℤ), Int.fract (x + n) = Int.fract x) ∧
    (∀ k : ℕ, ∃ x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier,
      x ≠ y ∧ x.view k = y.view k) :=
  ⟨vertex_card_is_four, vertex_split.1, the_figure_is_complete, closes_only_at_four,
   ⟨trinary_alone_does_not_close, five_overshoots⟩,
   ⟨simplex_four_is_tetra, simplex_four_selfDual⟩,
   discrete_fibre_is_a_lattice, spectral_pole_has_no_finite_presentation⟩

/-! ## Axiom footprint -/

#print axioms vertex_card_is_four
#print axioms vertex_split
#print axioms the_figure_is_complete
#print axioms simplex_four_is_tetra
#print axioms simplex_V
#print axioms simplex_four_closes
#print axioms trinary_alone_does_not_close
#print axioms five_overshoots
#print axioms faces_overtake_edges
#print axioms euler_large
#print axioms closes_only_at_four
#print axioms complementary_at_four
#print axioms simplex_four_selfDual
#print axioms two_routes_one_body
#print axioms discrete_fibre_is_a_lattice
#print axioms spectral_pole_has_no_finite_presentation
#print axioms bridge_is_finite_exact
#print axioms bridge_body_is_a_polytope

end RET.Convergence.BridgeBodyIsAPolytope
