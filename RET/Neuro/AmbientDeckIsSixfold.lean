/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.AmbientDeckIsSixfold — the ambient's own deck returns at six, by two routes with no
  shared step, so its quantum is a sixth and is not borrowed from the modulation group

The emission quantum at the ambient had been justified as "the repertoire's finest reach", citing
`TwoTGateWidths` and `six_is_max_order`. That is a fact about the **modulation group** acting on a
**unit's** deck, and nothing licenses carrying that division across to the ambient's own deck: the
ambient is not a view and its register is not the modulation repertoire. This module derives the
division from the ambient's own structure instead.

**Route 1 — the ambient's two refinements.** `ThreeModuliOneLattice` ships exactly two refinements of
the closure lattice, and both are the ambient's own:

  * **modulus 2**, the orientation refinement — `orientation_closed_iff_reinforcing` makes it the
    lattice where the orientation character returns, and `CouplingLegsAndAmbientFaces.face_is_
    orientation` says the ambient's two faces *are* that character. `SpinLadderTerminatesAtTwo.
    ambient_roles_two` gives the same two as the ambient's role-set {prior, posterior}.
  * **modulus 3**, the aspect refinement — `aspect_index_is_trinary` makes its index the trinary's
    cardinality, and `ambient_drives_every_view` puts the ambient onto all three.

They are independent (`refinements_independent`), they generate the closure lattice by Bézout
(`refinements_generate_closure`), and **both have returned exactly at their least common multiple**
(`both_closed_iff_six`). So the ambient's deck returns at `6` and nowhere sooner.

**Route 2 — the edge count, which mentions neither refinement.** `ambient_out_edges_are_six`: the
ambient has six forward out-edges, and `ambient_out_edges_are_two_per_view` splits them exactly two
per view. That is `2 × 3` read straight off the edge data. Same six, no shared step with Route 1 —
Principle 4's bar.

**So the quantum is a sixth** (`six_quanta_close_the_deck`), and `six_is_max_order` agreeing becomes a
third convergence rather than the ground it was being used as.

**The false variants are refuted**, which is what makes the count a derivation rather than a
restatement: the ambient does not drive some view once or three times
(`not_one_per_view`, `not_three_per_view`), and the six do not collapse onto fewer views
(`ambient_reaches_all_three`).

## Honest scope

0-sorry, no `native_decide`. Derived here: the six out-edges and their exact two-per-view split with
the false variants refuted; the quantum arithmetic. Cited, not re-proved: `both_closed_iff_six`,
`refinements_independent`, `refinements_generate_closure` (`ThreeModuliOneLattice`);
`ambient_drives_every_view` (`DirectedSkeletonAndTheBridgeCut`). **Identified**, and it is the
load-bearing step: that the modulus-2 refinement is the ambient's *role* exchange and the modulus-3
its *view* count. `ThreeModuliOneLattice` states the two moduli abstractly; attaching them to the
ambient is the reading, and Route 2 is why it is believed rather than assumed — it reaches the same
six without either attachment. No domain term occurs in any statement.
-/

import RET.Neuro.ThreeModuliOneLattice
import RET.Neuro.DirectedSkeletonAndTheBridgeCut
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.AmbientDeckIsSixfold

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Neuro.ThreeModuliOneLattice
  (OrientationClosed AspectClosed both_closed_iff_six refinements_independent
   refinements_generate_closure)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (ambient_drives_every_view)

/-! ## §1 — Route 1: the ambient's two refinements return together at six -/

/-- **Both refinements have returned exactly at six.** (Cited.) The ambient's deck therefore returns
at `6` and at no smaller positive value. -/
theorem deck_returns_at_six (x : ℝ) :
    (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6 :=
  both_closed_iff_six x

/-- **The two refinements are independent** — neither contains the other, so the six is a genuine
least common multiple and not one refinement restated. (Cited.) -/
theorem two_independent_refinements :
    (OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3) :=
  refinements_independent

/-- **And together they generate the closure lattice**, so the deck carries exactly these two pieces
of structure. (Cited, Bézout.) -/
theorem two_refinements_generate : ∃ a b : ℤ, 2 * a + 3 * b = 1 :=
  refinements_generate_closure

/-! ## §2 — Route 2: the edge count, mentioning neither refinement -/

/-- **The ambient has six forward out-edges.** -/
theorem ambient_out_edges_are_six :
    (Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6 := by decide

/-- **And they split exactly two per view.** `2 × 3`, read off the edge data with no refinement
mentioned. -/
theorem ambient_out_edges_are_two_per_view :
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.B)).card = 2 ∧
    (Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.S)).card = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The ambient reaches all three views** (cited), so the six is `2 × 3` and not `6 × 1`. -/
theorem ambient_reaches_all_three :
    RET.Neuro.DirectedSkeletonAndTheBridgeCut.GenStep Vertex.A Vertex.D ∧
    RET.Neuro.DirectedSkeletonAndTheBridgeCut.GenStep Vertex.A Vertex.B ∧
    RET.Neuro.DirectedSkeletonAndTheBridgeCut.GenStep Vertex.A Vertex.S :=
  ambient_drives_every_view

/-! ## §2½ — the false variants, refuted -/

/-- **The ambient does not drive any view exactly once.** -/
theorem not_one_per_view :
    ¬ ((Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 1) := by
  decide

/-- **Nor three times.** So `two per view` could have failed in either direction. -/
theorem not_three_per_view :
    ¬ ((Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 3) := by
  decide

/-- **And the out-edge count is not the trinary's own cardinality**, so the six is not the view count
wearing a second name. -/
theorem out_edges_are_not_three :
    ¬ ((Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 3) := by decide

/-! ## §3 — the quantum -/

/-- The ambient's deck quantum: one part of the sixfold division. -/
noncomputable def deckQuantum : ℝ := 1 / 6

/-- **Six quanta close the deck, and no fewer do.** -/
theorem six_quanta_close_the_deck : 6 * deckQuantum = 1 := by
  unfold deckQuantum; norm_num

theorem fewer_quanta_do_not_close (k : ℕ) (hk : k < 6) : (k : ℝ) * deckQuantum < 1 := by
  unfold deckQuantum
  have : (k : ℝ) < 6 := by exact_mod_cast hk
  linarith

/-! ## §4 — capstone -/

/-- **The ambient's deck is sixfold, by two routes with no shared step.**

(i) Its two refinements — orientation at modulus `2`, aspect at modulus `3` — are independent,
generate the closure lattice, and have both returned exactly at `6`.
(ii) Its forward out-edges number `6`, splitting exactly two per view across three views, with the
one-per-view and three-per-view variants refuted.
(iii) Hence the quantum is a sixth: six close the deck and fewer do not. -/
theorem ambient_deck_is_sixfold :
    (∀ x : ℝ, (OrientationClosed x ∧ AspectClosed x) ↔ ∃ n : ℤ, x = (n : ℝ) * 6) ∧
    ((OrientationClosed 2 ∧ ¬ AspectClosed 2) ∧ (AspectClosed 3 ∧ ¬ OrientationClosed 3)) ∧
    ((Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).1 = Vertex.A ∧ (endpoints e).2 ≠ Vertex.A).card = 6) ∧
    ((Finset.univ.filter fun e : EdgeLabel => endpoints e = (Vertex.A, Vertex.D)).card = 2) ∧
    (6 * deckQuantum = 1) ∧
    (∀ k : ℕ, k < 6 → (k : ℝ) * deckQuantum < 1) :=
  ⟨deck_returns_at_six, two_independent_refinements, ambient_out_edges_are_six,
   ambient_out_edges_are_two_per_view.1, six_quanta_close_the_deck, fewer_quanta_do_not_close⟩

/-! ## Axiom footprint -/

#print axioms deck_returns_at_six
#print axioms two_independent_refinements
#print axioms two_refinements_generate
#print axioms ambient_out_edges_are_six
#print axioms ambient_out_edges_are_two_per_view
#print axioms ambient_reaches_all_three
#print axioms not_one_per_view
#print axioms not_three_per_view
#print axioms out_edges_are_not_three
#print axioms six_quanta_close_the_deck
#print axioms fewer_quanta_do_not_close
#print axioms ambient_deck_is_sixfold

end RET.Neuro.AmbientDeckIsSixfold
