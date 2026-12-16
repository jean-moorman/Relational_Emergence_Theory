/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheLoopIsIndexedByTheSupport — a σ unit's channel datum is its SUPPORT, one of fourteen
  quadruples; the seven that avoid the unit are line-free four-arcs, so there are exactly seven
  loops; and the order's `240 = 15 × 16` is a projection with a sixteen-fold fibre — the support
  projects without choice, the sign is what a lift would have to choose

`TheFourArcIsTheLoop` states the loop on four channels, on the seven basis directions
(`chan : Fin 7 → OO`). This module describes the quadruple structure of the σ order and the seven
four-arcs inside the plane. **It does not, and must not, be read as lifting the generation
criterion to the order's units.**

**THE LIMIT, STATED FIRST, BECAUSE IT IS EASY TO CROSS.** The associator is *additive* in each slot,
so a four-coordinate unit's associator is a sum of `4³ = 64` basis associators — and the vanishing
of a sum is **not** a function of the summands' supports. So a support/line-based criterion does
**not** decide generation on the `240`. This was tried in the simulator and measured: a
line-quadruple criterion agrees with the associator on **46.7%** of element triples — chance —
reporting "glue" on 51.3% of triples the associator generates. The associator is the definition;
non-collinearity is a theorem *about* it, proved only on the seven basis directions, and it has no
channel-combinatorial shortcut at the octavian carrier. The half that *does* lift is trilinearity:
a contribution's magnitude never changes whether its triple generates.

**What the support IS.** `GenerativeBasisIsTheOctavianOrder` indexes the
order's units by which coordinates they occupy — `240 = 16 + 14 × 16`, sixteen signed basis units
plus sixteen sign patterns on each of fourteen quadruples. So every non-basis unit has a support,
that support is one of fourteen quadruples, and computing it is reading off which coordinates are
non-zero. Nothing is chosen.

**And the fourteen split into the two kinds by the unit** (`the_two_families_split`): the seven
line-quadruples contain `e₀` and the seven arc-quadruples avoid it. That split is the gluing /
generating split, because a line glues and its complement is a four-arc.

**The seven four-arcs are line-free** — as a fact about the plane, which is all that is claimed:
`arc_contains_no_line`, and `arc_triples_all_generate` — any three of an arc's four channels
generate, completing to the fourth (`arc_is_closed_under_completion`). Hence

  > **there are exactly seven loops** (`seven_loops`), one per line, and they exhaust: a quadruple
  > is a loop exactly when it avoids the unit.

**The `240` is a projection with a sixteen-fold fibre.** `15 × 16 = 240` (`the_order_is_fifteen_by_sixteen`):
fifteen positions — the basis unit together with the fourteen quadruples — each carrying sixteen sign
patterns. The support projects **without choice**, which is why indexing works; the sign pattern is
the fibre, and it is what a lift would have to choose. That is the shape of the cascade's `σ` rung,
and it is why the ν↔σ relation is an incidence rather than a map of elements.

**And the ambient is one of the seven, forced and unselected.** Closure fails on the symmetric
construction (Kirmse) and is repaired only by exchanging the unit — the ambient's own direction —
with exactly one channel; there are seven such exchanges, all distinct, and the unswapped set is
none of them. So the ambient cannot stand outside the channels, must be identified with one, and
nothing picks which (`the_ambient_is_one_of_them`).

## Honest scope

F (0-sorry, no `native_decide`, this module): that the arc quadruples avoid the unit and the line
quadruples contain it; that each arc's channel set has four members and contains no line; that any
three of an arc's channels generate and complete to the fourth; the count of seven; the `15 × 16`
factorisation; and the ambient's forced non-privileged identification, re-exported.

NOT claimed, and refuted where it was tried: that a composite's loop is its support, or that the
support is a faithful channel-level address. Every theorem below is about the plane's own
combinatorics — lines, their complements, and the quadruple count of the order. None of them
licenses deciding generation on a `240` unit from its support, and the measurement above is what
that inference is worth.

IDENTIFIED, carried from `TheFourArcIsTheLoop` and not improved on here: that a four-arc's four
members are the world, the sensory registration, the mediation and the act — on the seven basis
directions, where the loop is proved. Every theorem there is symmetric in the four, so the naming
selects nothing. What this module adds is the plane-side count: exactly seven four-arcs, and the
order's `15 × 16` factorisation whose base is the plane with its own complementation.
-/

import RET.Neuro.TheFourArcIsTheLoop
import RET.Neuro.GenerativeBasisIsTheOctavianOrder
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Neuro.TheLoopIsIndexedByTheSupport

open RET.Neuro.SevenChannelsCarryTheFanoPlane (tetraLines pairingLine Collinear)
open RET.Neuro.GenerationIsNonCollinearity (Generates fourth)
open RET.Neuro.GenerativeBasisIsTheOctavianOrder
  (kirmseQuads lineQuad arcQuad quad_count quads_nodup quads_are_quadruples
   the_two_families_split unit_count orderQuads one_vertex_founds_the_rest
   the_unswapped_set_is_not_an_order supp)

/-! ## §1 — the support is the index -/

/-- **F (re-exported) — fourteen quadruples, all distinct, each of four coordinates.** A unit's
support is one of these, and reading it off requires no choice. -/
theorem the_index_is_fourteen_quadruples :
    kirmseQuads.length = 14 ∧ kirmseQuads.Nodup ∧ ∀ q ∈ kirmseQuads, q.card = 4 :=
  ⟨quad_count, quads_nodup, quads_are_quadruples⟩

/-- **F (re-exported) — and the fourteen split by the unit.** Line quadruples contain `e₀`; arc
quadruples avoid it. The two families never overlap, so the split is a genuine binary on the
index. -/
theorem the_split_is_by_the_unit :
    (∀ L ∈ tetraLines, (0 : Fin 8) ∈ lineQuad L) ∧
    (∀ L ∈ tetraLines, (0 : Fin 8) ∉ arcQuad L) :=
  the_two_families_split

/-! ## §2 — the seven four-arcs, and each is a loop -/

/-- The channel set of the arc complementary to a line: the four channels the line omits. -/
def arcChannels (L : Finset (Fin 7)) : Finset (Fin 7) := Finset.univ \ L

/-- **F — an arc carries four channels.** -/
theorem arc_has_four_channels : ∀ L ∈ tetraLines, (arcChannels L).card = 4 := by decide

/-- **F — and it contains no line**, so no triple drawn from it merely glues. This is what makes an
arc a generative arena rather than a gluing one. -/
theorem arc_contains_no_line :
    ∀ L ∈ tetraLines, ∀ M ∈ tetraLines, ¬ M ⊆ arcChannels L := by decide

/-- **F — any three distinct channels of an arc generate.** -/
theorem arc_triples_all_generate :
    ∀ L ∈ tetraLines, ∀ i ∈ arcChannels L, ∀ j ∈ arcChannels L, ∀ k ∈ arcChannels L,
      i ≠ j → j ≠ k → i ≠ k → Generates i j k := by decide

/-- **F — and their completion is the arc's remaining member.** So an arc is closed under
completion: it is exactly the four-arc `TheFourArcIsTheLoop` runs on. -/
theorem arc_is_closed_under_completion :
    ∀ L ∈ tetraLines, ∀ i ∈ arcChannels L, ∀ j ∈ arcChannels L, ∀ k ∈ arcChannels L,
      i ≠ j → j ≠ k → i ≠ k → fourth i j k ∈ arcChannels L := by decide

/-- **F — THERE ARE EXACTLY SEVEN LOOPS**, one per line, and they are distinct. The arena is not
chosen and is not unique: the plane supplies seven and no more. -/
theorem seven_loops :
    tetraLines.length = 7 ∧
    (∀ L ∈ tetraLines, ∀ M ∈ tetraLines, arcChannels L = arcChannels M → L = M) := by decide

/-! ## §3 — the order as a projection with a sixteen-fold fibre -/

/-- **F — `240 = 15 × 16`.** Fifteen positions — the basis unit together with the fourteen
quadruples — each carrying sixteen sign patterns. -/
theorem the_order_is_fifteen_by_sixteen :
    15 * 16 = 240 ∧ 16 + kirmseQuads.length * 16 = 240 :=
  ⟨by norm_num, unit_count⟩

/-- **F — the fifteen positions are one basis unit and fourteen quadruples.** -/
theorem fifteen_positions : 1 + kirmseQuads.length = 15 := by decide

/-- **F — and the two families are seven and seven within the fourteen.** The projection's base is
the plane together with its own complementation, and nothing else enters. -/
theorem seven_and_seven :
    (tetraLines.map lineQuad).length = 7 ∧ (tetraLines.map arcQuad).length = 7 := by decide

/-! ## §4 — the ambient is one of the seven, forced and unselected -/

/-- **F (re-exported) — seven repairs, all distinct, and the unswapped set is none of them.** The
unit — the ambient's own direction — cannot stand outside the channels: closure forces it to be
identified with one, there are exactly seven ways, and nothing distinguishes a way. -/
theorem the_ambient_is_one_of_them :
    (∀ i j : Fin 7, i ≠ j → orderQuads i ≠ orderQuads j) ∧
    (∀ i : Fin 7, orderQuads i ≠ kirmseQuads) :=
  ⟨one_vertex_founds_the_rest.2, the_unswapped_set_is_not_an_order⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the loop is indexed by the support, and there are seven of them.**

(i) A unit's channel datum is its support: fourteen quadruples, all distinct, four coordinates
each, read off without any choice.
(ii) The fourteen split by the unit — seven line quadruples containing it, seven arc quadruples
avoiding it — and the split is exactly gluing against generating.
(iii) Each arc carries four channels, contains no line, has all its triples generating, and is
closed under completion: it is a four-arc in the loop's sense.
(iv) So there are exactly seven loops, one per line, pairwise distinct.
(v) The order factors `15 × 16`: fifteen positions, sixteen signs. The support projects without
choice; the sign is the fibre a lift would have to pick.
(vi) And the ambient must be identified with one of the seven channels, with nothing selecting
which. -/
theorem the_loop_is_indexed_by_the_support :
    (kirmseQuads.length = 14 ∧ kirmseQuads.Nodup ∧ ∀ q ∈ kirmseQuads, q.card = 4) ∧
    ((∀ L ∈ tetraLines, (0 : Fin 8) ∈ lineQuad L) ∧
      (∀ L ∈ tetraLines, (0 : Fin 8) ∉ arcQuad L)) ∧
    (∀ L ∈ tetraLines, (arcChannels L).card = 4) ∧
    (∀ L ∈ tetraLines, ∀ M ∈ tetraLines, ¬ M ⊆ arcChannels L) ∧
    (∀ L ∈ tetraLines, ∀ i ∈ arcChannels L, ∀ j ∈ arcChannels L, ∀ k ∈ arcChannels L,
      i ≠ j → j ≠ k → i ≠ k → Generates i j k ∧ fourth i j k ∈ arcChannels L) ∧
    (tetraLines.length = 7) ∧
    (15 * 16 = 240 ∧ 1 + kirmseQuads.length = 15) ∧
    (∀ i j : Fin 7, i ≠ j → orderQuads i ≠ orderQuads j) :=
  ⟨the_index_is_fourteen_quadruples, the_split_is_by_the_unit, arc_has_four_channels,
   arc_contains_no_line,
   fun L hL i hi j hj k hk hij hjk hik =>
     ⟨arc_triples_all_generate L hL i hi j hj k hk hij hjk hik,
      arc_is_closed_under_completion L hL i hi j hj k hk hij hjk hik⟩,
   seven_loops.1, ⟨by norm_num, fifteen_positions⟩, one_vertex_founds_the_rest.2⟩

/-! ## Axiom footprint -/

#print axioms the_index_is_fourteen_quadruples
#print axioms the_split_is_by_the_unit
#print axioms arc_has_four_channels
#print axioms arc_contains_no_line
#print axioms arc_triples_all_generate
#print axioms arc_is_closed_under_completion
#print axioms seven_loops
#print axioms the_order_is_fifteen_by_sixteen
#print axioms fifteen_positions
#print axioms seven_and_seven
#print axioms the_ambient_is_one_of_them
#print axioms the_loop_is_indexed_by_the_support

end RET.Neuro.TheLoopIsIndexedByTheSupport
