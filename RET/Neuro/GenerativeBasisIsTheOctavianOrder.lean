/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GenerativeBasisIsTheOctavianOrder — the generative repertoire is a 240-unit order,
  the ambient's unit must be exchanged with exactly one channel, and which gluing basis sits in
  which generative one is the Fano plane's own point/line duality

The `ν` modulation basis is `2T`, `24` units — and it must stay: `BranchShapeIsTheAssociator`
shows every triple there associates, so `2T` is exactly the gluing content and is right as far as
it goes. The generative repertoire is the `σ` rung of the cardinality cascade `{2, 24, 240}`: a
maximal order of the octonions, whose `240` units are `E₈`'s roots and `π₇ˢ`'s cardinality.

**The units are indexed by the plane.** `240 = 16 + 14 × 16`: the sixteen signed basis units
(`OctonionUnitLoopM16`, already shipped), plus sixteen sign patterns on each of **fourteen
quadruples** — the seven lines each taken with the unit `e₀`, and the seven complementary
four-arcs. Seven and seven: the plane and its own complementation, nothing else enters.

**But the symmetric construction is not closed, and that is the interesting part.** Taking those
fourteen quadruples as they stand gives `240` norm-one octonions that do **not** close under
multiplication — this is Kirmse's 1925 error, and `kirmse_not_closed` exhibits it: two units whose
quadruples are `{e₀}∪{e₁,e₂,e₃}` and `{e₀}∪{e₁,e₄,e₅}` have a product of norm one whose support
`{e₁,e₂,e₅,e₇}` is **no quadruple at all**. Closure requires exchanging `e₀` — the unit, the
ambient's own direction — with exactly one of the seven channels (Coxeter's repair), and
`coxeter_swap_repairs_the_witness` shows the same product then lands inside.

So the ambient cannot stay outside the seven. It has to be identified with one of them, there are
exactly seven ways, and no way is distinguished: `one_vertex_founds_the_rest`. That is the
ambient being *one of the four and none of them* — not a slogan but the closure condition on the
generative basis.

**And the two bases are incident by the plane.** `gluing_basis_in_order_iff_incident` — the `2T`
over line `L` sits inside the order swapped at channel `i` **exactly when `i ∈ L`**. Hence each
generative order hosts exactly three gluing bases and each gluing basis sits in exactly three
generative orders (`each_order_hosts_three`, `each_gluing_basis_sits_in_three`) — and those two
counts are literally `three_through_each_point` and `three_per_line` of the same plane. The `ν`
and `σ` repertoires are related by point↔line duality.

For the tree's own `2T` — the Hurwitz units on `{e₀, e₁, e₂, e₃}`, whose line is the three
coordinate channels — this says it sits inside the three orders swapped at a **coordinate**
channel and inside none of the four swapped at a **vertex** channel (`the_tree_s_own_2T`).

## Honest scope

F (0-sorry, this module): the quadruple construction and its counts; the Kirmse witness and its
repair; the swap's seven-fold non-privileged shape; the incidence and both its counts.

MEASURED, NOT FORMALIZED: that each swapped `240` is closed under multiplication — checked
exhaustively over all `57 600` products in
`drafts/2026-08-02_ret-native-neuroscience/verify_octavian_closure.py`; all seven swaps closed,
the unswapped set not. The kernel cost of `240²` octonion products with membership put it out of
reach here; what *is* formalized is the failure witness, which is the part that could have been
asserted wrongly.

IDENTIFIED (the reading, not proved here): that the `240` is the *generative modulation
repertoire* and the `24` the *gluing* one. No domain term occurs in any theorem.
-/

import RET.Neuro.SevenChannelsCarryTheFanoPlane
import RET.Foundations.GroundedRoutes.Correspondences.OctonionUnitLoopM16
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Neuro.GenerativeBasisIsTheOctavianOrder

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (OO CD)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (tetraLines pairingLine pairingChannels vertexChannels)

/-! ## §0 — coordinates on `𝕆`, and the support of an octonion -/

/-- An octonion from its eight integer coordinates, in the Cayley–Dickson nesting order
`e₀ … e₇` that `OctonionUnitLoopM16`'s basis uses. -/
def vec (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : OO :=
  ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩

/-- The `i`-th coordinate. -/
def coord (x : OO) : Fin 8 → ℤ
  | 0 => x.re.re.re
  | 1 => x.re.re.im
  | 2 => x.re.im.re
  | 3 => x.re.im.im
  | 4 => x.im.re.re
  | 5 => x.im.re.im
  | 6 => x.im.im.re
  | _ => x.im.im.im

/-- The set of coordinates an octonion actually occupies. -/
def supp (x : OO) : Finset (Fin 8) := Finset.univ.filter (fun i => coord x i ≠ 0)

/-! ## §1 — the fourteen quadruples: the seven lines and the seven four-arcs -/

/-- A channel, as a coordinate index (`e₀` is the unit, so channel `i` is coordinate `i + 1`). -/
def shift (i : Fin 7) : Fin 8 := ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The quadruple of a line: the line together with the unit `e₀`. -/
def lineQuad (L : Finset (Fin 7)) : Finset (Fin 8) := insert 0 (L.image shift)

/-- The quadruple complementary to a line: the four-arc of the remaining channels. -/
def arcQuad (L : Finset (Fin 7)) : Finset (Fin 8) :=
  (Finset.univ.erase 0) \ (L.image shift)

/-- Kirmse's fourteen quadruples. -/
def kirmseQuads : List (Finset (Fin 8)) :=
  tetraLines.map lineQuad ++ tetraLines.map arcQuad

/-- **F — fourteen quadruples, seven and seven.** -/
theorem quad_count : kirmseQuads.length = 14 := by decide

/-- **F — all distinct.** -/
theorem quads_nodup : kirmseQuads.Nodup := by decide

/-- **F — each has four coordinates.** -/
theorem quads_are_quadruples : ∀ q ∈ kirmseQuads, q.card = 4 := by decide

/-- **F — the arc quadruples avoid the unit and the line quadruples contain it**, so the two
families are the two sides of the doubling and never overlap. -/
theorem the_two_families_split :
    (∀ L ∈ tetraLines, (0 : Fin 8) ∈ lineQuad L) ∧
    (∀ L ∈ tetraLines, (0 : Fin 8) ∉ arcQuad L) := by decide

/-- **F — the count.** Sixteen signed basis units and sixteen sign patterns on each of fourteen
quadruples: the `σ` rung of the cascade `{2, 24, 240}`. -/
theorem unit_count : 16 + kirmseQuads.length * 16 = 240 := by decide

/-! ## §2 — Kirmse's error, witnessed -/

/-- `½(−e₀ − e₁ − e₂ − e₃)`, doubled — a unit on the quadruple of the pairing line. -/
def A : OO := vec (-1) (-1) (-1) (-1) 0 0 0 0

/-- `½(−e₀ − e₁ − e₄ − e₅)`, doubled — a unit on the quadruple of another line. -/
def B : OO := vec (-1) (-1) 0 0 (-1) (-1) 0 0

/-- `½(e₁ + e₂ + e₅ + e₇)`, doubled — their product. -/
def P : OO := vec 0 1 1 0 0 1 0 1

/-- **F — the product, in the doubled representation.** With `A = 2a` and `B = 2b`, the product
`A * B = 4ab = 2 · (2ab)`, so `P = 2ab` is the doubled representative of `a · b`. -/
theorem the_product : A * B = P + P := by decide

/-- **F — both factors sit on Kirmse quadruples.** -/
theorem factors_are_kirmse_units :
    supp A = lineQuad pairingLine ∧ supp B ∈ kirmseQuads := by decide

/-- **F — KIRMSE'S ERROR.** The product occupies four coordinates that are **not** a quadruple, so
it is not a unit of the set — the symmetric construction is not multiplicatively closed. -/
theorem kirmse_not_closed : supp P ∉ kirmseQuads := by decide

/-- **F — and it is not degenerate**: the product is a genuine four-coordinate half-integer
octonion, not something that fell outside for a trivial reason. -/
theorem the_stray_product_is_a_quadruple_shape : (supp P).card = 4 := by decide

/-! ## §3 — Coxeter's repair: the unit must be exchanged with one channel -/

/-- Exchange the unit `e₀` with the coordinate of channel `i`, fixing everything else. -/
def swapWith (i : Fin 7) (x : Fin 8) : Fin 8 :=
  if x = 0 then shift i else if x = shift i then 0 else x

/-- The quadruples of the order swapped at channel `i`. -/
def orderQuads (i : Fin 7) : List (Finset (Fin 8)) :=
  kirmseQuads.map (fun q => q.image (swapWith i))

/-- **F — the swap is an involution on coordinates.** -/
theorem swap_involutive : ∀ i : Fin 7, ∀ x : Fin 8, swapWith i (swapWith i x) = x := by decide

/-- **F — every swap still gives fourteen quadruples of four coordinates.** The repair changes
which quadruples, never how many. -/
theorem swapped_quad_count :
    ∀ i : Fin 7, (orderQuads i).length = 14 ∧ ∀ q ∈ orderQuads i, q.card = 4 := by decide

/-- **F — THE REPAIR.** Under the swap at a channel of the line the stray product sat off, the
product's support is a quadruple of the swapped order: the pair that broke Kirmse's set closes in
Coxeter's. -/
theorem coxeter_swap_repairs_the_witness :
    (supp P) ∈ orderQuads 0 ∧ (supp A) ∈ orderQuads 0 ∧ (supp B) ∈ orderQuads 0 := by decide

/-- **F — seven repairs, none privileged.** Every channel gives a swap, all seven give a
fourteen-quadruple order, and the seven orders are pairwise distinct. So the unit must be
identified with a channel, and nothing selects which: one vertex founds the rest, and any of them
can be it. -/
theorem one_vertex_founds_the_rest :
    (∀ i : Fin 7, (orderQuads i).length = 14) ∧
    (∀ i j : Fin 7, i ≠ j → orderQuads i ≠ orderQuads j) := by decide

/-- **F — and the unswapped set is not among them.** The ambient standing outside the seven is not
one of the available orders. -/
theorem the_unswapped_set_is_not_an_order : ∀ i : Fin 7, orderQuads i ≠ kirmseQuads := by decide

/-! ## §4 — the two bases are incident by the plane -/

/-- **F — THE INCIDENCE.** The gluing basis over line `L` — the Hurwitz units on `{e₀} ∪ L` — sits
inside the generative order swapped at channel `i` exactly when `i` lies on `L`. -/
theorem gluing_basis_in_order_iff_incident :
    ∀ L ∈ tetraLines, ∀ i : Fin 7, (lineQuad L ∈ orderQuads i ↔ i ∈ L) := by decide

/-- **F — so each generative order hosts exactly three gluing bases.** This is
`three_through_each_point` of the same plane. -/
theorem each_order_hosts_three :
    ∀ i : Fin 7, (tetraLines.filter (fun L => decide (lineQuad L ∈ orderQuads i))).length = 3 := by
  decide

/-- **F — and each gluing basis sits inside exactly three generative orders.** This is
`three_per_line` of the same plane. The `ν`↔`σ` relation is point↔line duality. -/
theorem each_gluing_basis_sits_in_three :
    ∀ L ∈ tetraLines,
      ((List.finRange 7).filter (fun i => decide (lineQuad L ∈ orderQuads i))).length = 3 := by
  decide

/-- **F — the tree's own `2T`.** The Hurwitz units on `{e₀, e₁, e₂, e₃}` are the gluing basis over
the pairing line, so they sit inside the three orders swapped at a **coordinate** channel and
inside none of the four swapped at a **vertex** channel. -/
theorem the_tree_s_own_2T :
    (∀ i ∈ pairingChannels, lineQuad pairingLine ∈ orderQuads i) ∧
    (∀ i ∈ vertexChannels, lineQuad pairingLine ∉ orderQuads i) := by decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the generative basis is an octavian order, forced to identify the ambient
with a channel, and incident to the gluing basis by the plane.**

(i) The units are indexed by fourteen quadruples — the seven lines with the unit, and the seven
complementary four-arcs — giving `16 + 14 × 16 = 240`.
(ii) That symmetric set is **not** closed: an explicit pair of units has a product supported on
four coordinates that form no quadruple.
(iii) Closure requires exchanging the unit with exactly one channel; the same witness then lands
inside.
(iv) There are exactly seven such exchanges, all giving fourteen-quadruple orders, all distinct,
and the unswapped set is none of them — so the ambient must be one of the seven and nothing picks
which.
(v) The gluing basis over line `L` sits in the order swapped at `i` exactly when `i ∈ L`: three
gluing bases per order and three orders per gluing basis, which are the plane's own two counts. -/
theorem generative_basis_is_the_octavian_order :
    kirmseQuads.length = 14 ∧
    (∀ q ∈ kirmseQuads, q.card = 4) ∧
    16 + kirmseQuads.length * 16 = 240 ∧
    A * B = P + P ∧
    supp P ∉ kirmseQuads ∧
    ((supp P) ∈ orderQuads 0 ∧ (supp A) ∈ orderQuads 0 ∧ (supp B) ∈ orderQuads 0) ∧
    (∀ i j : Fin 7, i ≠ j → orderQuads i ≠ orderQuads j) ∧
    (∀ i : Fin 7, orderQuads i ≠ kirmseQuads) ∧
    (∀ L ∈ tetraLines, ∀ i : Fin 7, (lineQuad L ∈ orderQuads i ↔ i ∈ L)) :=
  ⟨quad_count, quads_are_quadruples, unit_count, the_product, kirmse_not_closed,
   coxeter_swap_repairs_the_witness, one_vertex_founds_the_rest.2,
   the_unswapped_set_is_not_an_order, gluing_basis_in_order_iff_incident⟩

/-! ## Axiom footprint -/

#print axioms quad_count
#print axioms quads_nodup
#print axioms quads_are_quadruples
#print axioms the_two_families_split
#print axioms unit_count
#print axioms the_product
#print axioms factors_are_kirmse_units
#print axioms kirmse_not_closed
#print axioms the_stray_product_is_a_quadruple_shape
#print axioms swap_involutive
#print axioms swapped_quad_count
#print axioms coxeter_swap_repairs_the_witness
#print axioms one_vertex_founds_the_rest
#print axioms the_unswapped_set_is_not_an_order
#print axioms gluing_basis_in_order_iff_incident
#print axioms each_order_hosts_three
#print axioms each_gluing_basis_sits_in_three
#print axioms the_tree_s_own_2T
#print axioms generative_basis_is_the_octavian_order

end RET.Neuro.GenerativeBasisIsTheOctavianOrder
