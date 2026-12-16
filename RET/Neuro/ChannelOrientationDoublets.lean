/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ChannelOrientationDoublets — the seven channels are not alike: three of them carry no
  orientation content at all, and on the other four the two orientations pair off with widths
  summing to exactly half a rung

`TwoTAxisCount` counts seven axes and splits them `3 + 4` by shape (coordinate / body-diagonal).
`MirrorSectorsOfModulation` splits the 24 by orientation `9 + 6 + 9`. Those two partitions are
usually read as independent facts about the same group. They are not independent: **each determines
the other**, and the joint table has exactly five cells.

  | sector     | `Re q` | order | axis class    | count | width |
  |---|---|---|---|---|---|
  | preserving | `> 0`  | 1     | axis-free     | 1     | (0)   |
  | preserving | `> 0`  | 6     | body-diagonal | 8     | `⅙`   |
  | **fixed**  | `= 0`  | 4     | **coordinate**| 6     | `¼`   |
  | reversing  | `< 0`  | 2     | axis-free     | 1     | `½`   |
  | reversing  | `< 0`  | 3     | body-diagonal | 8     | `⅓`   |

Read down the axis-class column and the content appears:

  * the **three coordinate axes carry order 4 and nothing else** (`coordinate_axis_forces_order_four`),
    so every element on them has vanishing real part — they are **orientation-free**
    (`coordinate_axes_are_orientation_free`). On those channels there is no reinforcing /
    non-reinforcing distinction to make: `MirrorClassInvolution` shows this is exactly the class the
    mirror fixes, and `MirrorPoleSynchrony` shows it is exactly where mirror-related sources compose
    silently. Three independent routes, one conclusion, and none of them mentions the others.
  * the **four body-diagonal axes carry orders 3 and 6, two elements of each**
    (`diagonal_axis_forces_order_three_or_six`, `diagonal_axis_card`), and the mirror `q ↦ −q`
    exchanges the two orders **without leaving the axis** (`mirror_swaps_six_to_three`,
    `mirror_swaps_three_to_six`). So each of those four channels carries a mirror-paired **doublet**,
    one member orientation-preserving and one orientation-reversing.
  * the **axis-free pair** is the centre `{1, −1}`: the identity, which modulates nothing, and the
    mirror, whose gate is the whole return leg.

The doublet's two widths are not two parameters. `MirrorSectorsOfModulation.width_mirror` gives
`width (−r) = ½ − width r` for every real `r`, hence unconditionally

  > **the two orientations of one channel have gate widths summing to exactly `½`**
  > (`widths_complementary`, `unit_widths_complementary`),

and `½` is precisely the bound `ReturnLegConfinement.width_le_half` puts on every gate whatsoever —
the length of the return leg. So on any single channel the preserving and reversing reaches
**exactly partition the leg on which control is possible at all**: no gap, no overlap, nothing left
over. On the body-diagonal channels this is `⅙ + ⅓` (`diagonal_doublet_widths`), a reach ratio of
exactly `2`; on the coordinate channels it degenerates to `¼ + ¼`, which is the same statement about
a channel whose two orientations have been identified; on the axis-free pair it is `0 + ½`.

## What is proved (0-sorry, no `native_decide`)

  * `order_four_axes_coordinate`, `order_three_axes_diagonal`, `order_six_axes_diagonal` — which
    order occupies which axis class;
  * `coordinate_axis_forces_order_four`, `diagonal_axis_forces_order_three_or_six` — and the
    converses, so the two partitions determine each other;
  * `coordinate_axes_are_orientation_free` — every element on a coordinate axis has vanishing real
    part, so those channels carry no orientation distinction;
  * `diagonal_axes_carry_both_orientations` — and the other four carry both, so the vanishing is a
    property of the three and not of the group;
  * `mirror_swaps_six_to_three` / `mirror_swaps_three_to_six` — the mirror exchanges the doublet
    without leaving the axis;
  * `widths_complementary` — `width r + width (−r) = ½` for **every** real `r`;
  * `diagonal_doublet_widths` — the doublet's widths are `⅙` and `⅓`, summing to `½`;
  * `channel_card` — 2 elements on each coordinate axis, 4 on each body-diagonal axis;
  * `no_modulation_is_intrinsically_closing`, `wider_gate_fires_from_further_back`,
    `reversing_member_is_more_permissive`, `centre_exchanges_closure_and_mirror` — §8, the reading
    the doublet does *not* support.

No domain reading is asserted: every statement is about `2T` and about `arccos`. §8 in particular
refutes the obvious one.
-/

import RET.Neuro.MirrorSectorsOfModulation
import RET.Neuro.MirrorBlindIdentification
import Mathlib.Tactic

namespace RET.Neuro.ChannelOrientationDoublets

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.ReturnLegConfinement (width width_le_half principal_width_eq_inv_order)
open RET.Neuro.MirrorSectorsOfModulation (width_mirror)
open RET.Neuro.TwoTAxisCount (imZero canonAxis axial axes coordAxes axis_count axis_split)

/-! ## §1 — the body-diagonal axes -/

/-- The four axes that are not coordinate directions: all three imaginary coordinates nonzero. -/
def diagAxes : List (ℤ × ℤ × ℤ) :=
  axes.filter (fun v => decide (v.1 ≠ 0 ∧ v.2.1 ≠ 0 ∧ v.2.2 ≠ 0))

/-- **REAL — there are four of them, and with the three coordinate axes they exhaust the seven.** -/
theorem diag_axes_card : diagAxes.length = 4 := by decide

theorem axis_classes_exhaust :
    coordAxes.length + diagAxes.length = axes.length ∧ axes.length = 7 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **REAL — the two axis classes are disjoint.** -/
theorem axis_classes_disjoint : ∀ a ∈ coordAxes, a ∉ diagAxes := by decide

/-! ## §2 — each order occupies one axis class, and each axis class one set of orders -/

/-- **REAL — the order-4 class sits on the three coordinate axes.** -/
theorem order_four_axes_coordinate :
    ∀ q ∈ units, order q = 4 → canonAxis q ∈ coordAxes := by decide

/-- **REAL — the order-3 class sits on the four body-diagonal axes.** -/
theorem order_three_axes_diagonal :
    ∀ q ∈ units, order q = 3 → canonAxis q ∈ diagAxes := by decide

/-- **REAL — so does the order-6 class.** -/
theorem order_six_axes_diagonal :
    ∀ q ∈ units, order q = 6 → canonAxis q ∈ diagAxes := by decide

/-- **REAL — conversely, a coordinate axis admits order 4 and nothing else.** With
`order_four_axes_coordinate` this makes the axis class and the order two names for one partition. -/
theorem coordinate_axis_forces_order_four :
    ∀ q ∈ axial, canonAxis q ∈ coordAxes → order q = 4 := by decide

/-- **REAL — and a body-diagonal axis admits orders 3 and 6 and nothing else.** -/
theorem diagonal_axis_forces_order_three_or_six :
    ∀ q ∈ axial, canonAxis q ∈ diagAxes → order q = 3 ∨ order q = 6 := by decide

/-! ## §3 — three of the seven channels carry no orientation content -/

/-- **REAL — every element on a coordinate axis has vanishing real part.** So those three channels
lie entirely in the mirror-fixed sector: on them there is no orientation-preserving element and no
orientation-reversing one, hence no reinforcing / non-reinforcing distinction to draw. -/
theorem coordinate_axes_are_orientation_free :
    ∀ q ∈ axial, canonAxis q ∈ coordAxes → q.a = 0 := by decide

/-- **REAL — the other four channels carry both orientations.** So the vanishing above is a fact
about the three coordinate axes and not a degeneracy of the group. -/
theorem diagonal_axes_carry_both_orientations :
    ∀ a ∈ diagAxes,
      (∃ q ∈ units, canonAxis q = a ∧ 0 < q.a) ∧ (∃ q ∈ units, canonAxis q = a ∧ q.a < 0) := by
  decide

/-- **REAL — and no coordinate axis carries either orientation.** -/
theorem coordinate_axes_carry_neither_orientation :
    ∀ a ∈ coordAxes, ¬ (∃ q ∈ axial, canonAxis q = a ∧ q.a ≠ 0) := by decide

/-! ## §4 — the mirror exchanges the doublet without leaving the channel -/

/-- **REAL — the mirror carries an order-6 element to an order-3 element on the same axis.** -/
theorem mirror_swaps_six_to_three :
    ∀ q ∈ units, order q = 6 →
      order (mul negOne q) = 3 ∧ canonAxis (mul negOne q) = canonAxis q := by decide

/-- **REAL — and back.** So the two orientations of a body-diagonal channel are a mirror pair, and
the pairing is internal to the channel: the mirror never moves content between channels. -/
theorem mirror_swaps_three_to_six :
    ∀ q ∈ units, order q = 3 →
      order (mul negOne q) = 6 ∧ canonAxis (mul negOne q) = canonAxis q := by decide

/-- **REAL — the mirror never leaves the axis, on any axial element.** The stronger statement the
two above are instances of. -/
theorem mirror_preserves_axis :
    ∀ q ∈ axial, canonAxis (mul negOne q) = canonAxis q := by decide

/-! ## §5 — the two widths of a channel sum to exactly half a rung -/

/-- **REAL — for every real `r`, the two orientations' widths sum to `½`.** Immediate from
`width_mirror` and unconditional in `r`: no membership, no finite order, nothing. And `½` is exactly
the bound `width_le_half` places on every gate whatsoever — the length of the return leg. So a
channel's two orientations partition the leg on which control is possible at all. -/
theorem widths_complementary (r : ℝ) : width r + width (-r) = 1 / 2 := by
  rw [width_mirror]; ring

/-- **REAL — the sum is the maximal single width.** Stated so the coincidence is visible: the pair's
total reach is the largest reach any one gate can have. -/
theorem complement_sum_is_the_bound (r : ℝ) :
    width r + width (-r) = 1 / 2 ∧ width r ≤ 1 / 2 ∧ width (-r) ≤ 1 / 2 :=
  ⟨widths_complementary r, width_le_half r, width_le_half (-r)⟩

/-- The mirror negates the represented real part. -/
theorem reR_mirror (q : HQ) (hq : q ∈ units) : reR (mul negOne q) = - reR q := by
  unfold reR
  rw [RET.Neuro.MirrorBlindIdentification.mirror_negates_re q hq]
  push_cast; ring

/-- **REAL — the complementarity, on the units.** A modulation and its mirror partner have gate
widths summing to `½`. -/
theorem unit_widths_complementary (q : HQ) (hq : q ∈ units) :
    width (reR q) + width (reR (mul negOne q)) = 1 / 2 := by
  rw [reR_mirror q hq]; exact widths_complementary _

/-! ## §6 — the body-diagonal doublet: `⅙` and `⅓` -/

/-- **REAL — a body-diagonal channel's doublet has widths `⅙` (preserving) and `⅓` (reversing),
summing to `½`.** The reversing member's reach is exactly twice the preserving member's, and there
is no parameter anywhere: the widths are `1/order` and the orders are forced by the axis class. -/
theorem diagonal_doublet_widths (q : HQ) (hq : q ∈ units) (h6 : order q = 6) :
    width (reR q) = 1 / 6 ∧
    width (reR (mul negOne q)) = 1 / 3 ∧
    width (reR q) + width (reR (mul negOne q)) = 1 / 2 := by
  have hq1 : order q ≠ 1 := by rw [h6]; norm_num
  have hw6 : width (reR q) = 1 / 6 := by
    rw [principal_width_eq_inv_order q hq hq1, h6]; norm_num
  obtain ⟨h3, _⟩ := mirror_swaps_six_to_three q hq h6
  have hm : mul negOne q ∈ units := RET.Neuro.MirrorBlindIdentification.mirror_mem q hq
  have hm1 : order (mul negOne q) ≠ 1 := by rw [h3]; norm_num
  have hw3 : width (reR (mul negOne q)) = 1 / 3 := by
    rw [principal_width_eq_inv_order _ hm hm1, h3]; norm_num
  exact ⟨hw6, hw3, unit_widths_complementary q hq⟩

/-- **REAL — the reversing member's reach is exactly twice the preserving member's.** -/
theorem doublet_reach_ratio_is_two (q : HQ) (hq : q ∈ units) (h6 : order q = 6) :
    width (reR (mul negOne q)) = 2 * width (reR q) := by
  obtain ⟨h6w, h3w, _⟩ := diagonal_doublet_widths q hq h6
  rw [h6w, h3w]; norm_num

/-- **REAL — on a coordinate channel the complementarity degenerates to `¼ + ¼`.** The same identity
about a channel whose two orientations have been identified: the mirror does not move it
(`MirrorSectorsOfModulation.width_mirror_fixed_iff_quarter`), so there is one width, taken twice. -/
theorem coordinate_channel_widths (q : HQ) (hq : q ∈ units) (h4 : order q = 4) :
    width (reR q) = 1 / 4 ∧ width (reR (mul negOne q)) = 1 / 4 := by
  have hq1 : order q ≠ 1 := by rw [h4]; norm_num
  have hw : width (reR q) = 1 / 4 := by
    rw [principal_width_eq_inv_order q hq hq1, h4]; norm_num
  refine ⟨hw, ?_⟩
  have := unit_widths_complementary q hq
  rw [hw] at this; linarith

/-! ## §7 — how many elements sit on a channel -/

/-- The elements carrying a given axis. -/
def onAxis (a : ℤ × ℤ × ℤ) : List HQ := axial.filter (fun q => decide (canonAxis q = a))

/-- **REAL — a coordinate channel carries two elements, a body-diagonal channel four.** With the
counts `3` and `4` this is `3·2 + 4·4 + 2 = 24`: the whole group, sorted by channel. -/
theorem channel_card :
    (∀ a ∈ coordAxes, (onAxis a).length = 2) ∧
    (∀ a ∈ diagAxes, (onAxis a).length = 4) := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **REAL — the channel decomposition accounts for every element.** Three coordinate channels of
two, four body-diagonal channels of four, and the two axis-free central elements. -/
theorem channels_exhaust_the_group :
    3 * 2 + 4 * 4 + 2 = units.length := by decide

/-! ## §8 — what the doublet is NOT: the sector is not an intrinsic character

The doublet invites a reading it does not support, and the substrate refutes it directly. One is
tempted to call the orientation-preserving member of a channel "the driving one" and the reversing
member "the blocking one", making the sector an intrinsic property of the modulation. Two shipped
facts forbid it.

First, the width is **permissiveness**, and it runs the wrong way for that reading. A modulation
fires a target sitting at deck phase `D` exactly when `D + w ≥ 1` (`ReturnLegConfinement`), so a
*wider* gate fires from *further back* (`wider_gate_fires_from_further_back`). The reversing member
of every doublet is the wider one — `⅓` against `⅙` — so it is the *more* permissive of the two, and
the axis-free reversing element (the centre, width `½`) is the most permissive modulation there is.

Second, and decisively, **no modulation has a fixed effect at all**: for every admissible width
there are target phases it carries to closure and target phases it does not
(`no_modulation_is_intrinsically_closing`). Whether a contribution drives or blocks is a property of
the *pair* — the modulation together with the target's phase — and never of the modulation alone.
That is the same shape as `TwoRegisterBlockade.common_shift_invisible`, which says a blockade is a
relation between two spirals and never a property of a coordinate.

What the centre does is sharper than "blocking": a half-rung shift **exchanges the closure point and
the half-deck** (`centre_exchanges_closure_and_mirror`), carrying a just-closed state to maximal
tension and a maximally-tense state to closure, and being its own inverse. It is the closure/mirror
exchange — precisely the distinction `MirrorBlindIdentification` proves a mirror-blind readout
loses.

So the classification of ways to *hold a weld open* belongs to the blockade analysis
(`BlockadeKindsExhaust`), which is about states of a pair, and not to the orientation sector, which
is about modulations. -/

/-- **REAL — a wider gate fires from further back.** Width is permissiveness: if `w₁ ≤ w₂` then every
phase the narrower gate closes, the wider one closes too. -/
theorem wider_gate_fires_from_further_back {w₁ w₂ D : ℝ} (hle : w₁ ≤ w₂) (h : 1 ≤ D + w₁) :
    1 ≤ D + w₂ := by linarith

/-- **REAL — the reversing member of a body-diagonal doublet is the *more* permissive one.** Its
reach is `⅓` against the preserving member's `⅙`, so any reading that makes the reversing sector
intrinsically blocking has the inequality backwards. -/
theorem reversing_member_is_more_permissive (q : HQ) (hq : q ∈ units) (h6 : order q = 6) :
    width (reR q) < width (reR (mul negOne q)) := by
  obtain ⟨h6w, h3w, _⟩ := diagonal_doublet_widths q hq h6
  rw [h6w, h3w]; norm_num

/-- **REAL — no modulation is intrinsically closing.** For every admissible width there is a target
phase in `[0,1)` it carries to closure and a target phase in `[0,1)` it does not. So "drives" and
"blocks" are not properties a modulation can have; they are properties of the modulation together
with the phase it meets. -/
theorem no_modulation_is_intrinsically_closing {w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) :
    (∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ 1 ≤ D + w) ∧ (∃ D : ℝ, 0 ≤ D ∧ D < 1 ∧ D + w < 1) := by
  constructor
  · exact ⟨1 - w, by linarith, by linarith, by linarith⟩
  · exact ⟨0, le_refl 0, by norm_num, by linarith⟩

/-- **REAL — the centre exchanges the closure point and the half-deck.** A half-rung shift carries
`0` to `½` and `½` to `1`, and two of them return: the closure/mirror exchange, its own inverse. -/
theorem centre_exchanges_closure_and_mirror :
    (0 : ℝ) + 1 / 2 = 1 / 2 ∧ (1 : ℝ) / 2 + 1 / 2 = 1 ∧ ∀ D : ℝ, D + 1 / 2 + 1 / 2 = D + 1 := by
  refine ⟨by norm_num, by norm_num, fun D => by ring⟩

/-! ## §9 — capstone -/

/-- **REAL (assembled) — the seven channels carry three different kinds of content.**
(i) The order and the axis class determine each other: order 4 sits exactly on the three coordinate
axes, orders 3 and 6 exactly on the four body-diagonal ones.
(ii) The three coordinate channels are orientation-free — every element on them has vanishing real
part — while the four body-diagonal channels carry both orientations.
(iii) The mirror exchanges orders 6 and 3 without leaving the axis, so each body-diagonal channel
carries a mirror-paired doublet.
(iv) The two widths of any mirror pair sum to exactly `½`, which is the bound on every gate — so a
channel's two orientations partition the return leg exactly. On a body-diagonal channel this is
`⅙ + ⅓`, a reach ratio of `2`; on a coordinate channel it degenerates to `¼ + ¼`.
(v) Two elements sit on each coordinate channel and four on each body-diagonal one, which with the
two central elements is the whole group. -/
theorem channel_orientation_doublets :
    (∀ q ∈ units, order q = 4 → canonAxis q ∈ coordAxes) ∧
    (∀ q ∈ axial, canonAxis q ∈ coordAxes → order q = 4) ∧
    (∀ q ∈ axial, canonAxis q ∈ coordAxes → q.a = 0) ∧
    (∀ a ∈ diagAxes,
      (∃ q ∈ units, canonAxis q = a ∧ 0 < q.a) ∧ (∃ q ∈ units, canonAxis q = a ∧ q.a < 0)) ∧
    (∀ q ∈ units, order q = 6 →
      order (mul negOne q) = 3 ∧ canonAxis (mul negOne q) = canonAxis q) ∧
    (∀ r : ℝ, width r + width (-r) = 1 / 2) ∧
    (∀ q ∈ units, ∀ _ : order q = 6, width (reR q) = 1 / 6) ∧
    (coordAxes.length = 3 ∧ diagAxes.length = 4) :=
  ⟨order_four_axes_coordinate, coordinate_axis_forces_order_four,
   coordinate_axes_are_orientation_free, diagonal_axes_carry_both_orientations,
   mirror_swaps_six_to_three, widths_complementary,
   fun q hq h6 => (diagonal_doublet_widths q hq h6).1,
   ⟨axis_split.1, diag_axes_card⟩⟩

/-! ## Axiom footprint -/

#print axioms diag_axes_card
#print axioms order_four_axes_coordinate
#print axioms coordinate_axis_forces_order_four
#print axioms diagonal_axis_forces_order_three_or_six
#print axioms coordinate_axes_are_orientation_free
#print axioms diagonal_axes_carry_both_orientations
#print axioms mirror_swaps_six_to_three
#print axioms mirror_preserves_axis
#print axioms widths_complementary
#print axioms unit_widths_complementary
#print axioms diagonal_doublet_widths
#print axioms doublet_reach_ratio_is_two
#print axioms coordinate_channel_widths
#print axioms channel_card
#print axioms wider_gate_fires_from_further_back
#print axioms reversing_member_is_more_permissive
#print axioms no_modulation_is_intrinsically_closing
#print axioms centre_exchanges_closure_and_mirror
#print axioms channel_orientation_doublets

end RET.Neuro.ChannelOrientationDoublets
