/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.MirrorPoleSynchrony — a modulation and its mirror partner cancel on exactly one class,
  and that class is the mediator

Two populations related by the mirror act on a shared target. Each contributes a modulation; the
mirror partner of `q` is `−q` (`MirrorBlindIdentification.mirror_negates_re`, `gate_pair`: half a
rung away). What does the pair contribute *together*? The composite is `q · (−q) = −q²`, and:

  > **`q · (−q) = 1` exactly when `q` has order 4** (`mirror_partner_cancels_iff_order_four`),
  > which is exactly when `q` has vanishing real part (`mirror_partner_cancels_iff_re_zero`),
  > which is exactly the class the mirror involution fixes
  > (`MirrorClassInvolution.mirror_fixes_iff_re_zero`).

So there is exactly one kind of modulation on which two mirror-related sources can act
simultaneously and leave the target unmodulated — and it is the **mediator** class: order 4,
vanishing real part, six elements, gate width `¼`. `PairedSpiralTension.mirror_fixed_class_is_mediator`
already identifies that class with the quarter-deck point `i`; `MirrorSectorsOfModulation` shows `¼`
is independently the unique fixed point of the mirror's action on widths (`w ↦ ½ − w`). Three
routes, one channel.

**What happens on the other kinds is not nothing.** The residue `−q²` is graded
(`mirror_partner_residue_order`): on the central kinds (orders 1 and 2) it is the **mirror itself** —
the widest gate, `½`, maximal disruption; on the axial kinds (orders 3 and 6) it is an order-6
element — width `⅙`, the narrowest nonzero gate; and only on the mediator is it the identity. Silent
bilateral coincidence is available on one class and on no other.

**And the channel is not any three of the seven.** The six order-4 elements are `±i, ±j, ±k`, whose
axes are exactly the three **coordinate** axes (`sync_axes_are_coordinate`) — none of the four
body-diagonal axes carries the synchrony class.

**Why it must be an event and cannot be a standing identification.** Identifying `q` with `−q`
outright is passing to the quotient by the centre, which has 12 elements against the group's 24
(`MirrorBlindIdentification.quotient_card`) — half the modulation capacity — and what is lost is
precisely the closure/mirror distinction (`gate_pair`: the partner sits half a rung away, and a rung
apart is closure while half a rung apart is the mirror). So mirror poles cannot be *held* identified;
they can only be *transiently* composed, on the one class where composing costs nothing.

## What is proved (0-sorry, no `native_decide`)

  * `mirror_partner_cancels_iff_order_four` / `..._iff_re_zero` — the cancellation, decided over the
    constructed group;
  * `sync_class_card` — six elements;
  * `sync_iff_mirror_fixed_kind` — the cancelling class is the mirror-fixed conjugacy class;
  * `mirror_partner_residue_order` — the graded residue on the other kinds;
  * `sync_axes_are_coordinate` — the class occupies the three coordinate axes exactly;
  * `sync_class_width` — its gate width is `¼`, the fixed point of the mirror's width action;
  * `standing_identification_halves_capacity` — re-exported cost.

No domain reading is asserted: every statement is about `2T`.
-/

import RET.Neuro.MirrorSectorsOfModulation
import RET.Neuro.MirrorBlindIdentification
import RET.Neuro.PairedSpiralTension
import Mathlib.Tactic

namespace RET.Neuro.MirrorPoleSynchrony

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.ReturnLegConfinement (width)
open RET.Neuro.MirrorSectorsOfModulation (width_mirror_fixed_iff_quarter fixed_sector_width)

/-! ## §1 — the mirror partner, and what the pair contributes together -/

/-- The **mirror partner** of a modulation: `−q`, half a rung away on the deck
(`MirrorBlindIdentification.gate_pair`). -/
def partner (q : HQ) : HQ := mul negOne q

/-- What a modulation and its mirror partner contribute **together**: the composite `q · (−q)`. -/
def bilateral (q : HQ) : HQ := mul q (partner q)

theorem partner_mem : ∀ q ∈ units, partner q ∈ units := by decide

theorem bilateral_mem : ∀ q ∈ units, bilateral q ∈ units := by decide

/-! ## §2 — the cancellation happens on exactly one class -/

/-- **REAL — a modulation and its mirror partner cancel exactly on the order-4 class.** `q · (−q)`
is the identity precisely when `q² = −1`, i.e. precisely when `q` is a quarter-turn. Decided over the
constructed group, not over a definition named to encode it. -/
theorem mirror_partner_cancels_iff_order_four :
    ∀ q ∈ units, (bilateral q = one ↔ order q = 4) := by decide

/-- **REAL — equivalently, exactly on the vanishing-real-part class.** -/
theorem mirror_partner_cancels_iff_re_zero :
    ∀ q ∈ units, (bilateral q = one ↔ q.a = 0) := by decide

/-- **REAL — the cancelling class has six elements** — the tetrahedron's six edges. -/
theorem sync_class_card :
    (units.filter (fun q => decide (bilateral q = one))).length = 6 := by decide

/-- **REAL — the cancelling class IS the mirror-fixed conjugacy class.** Composing
`mirror_partner_cancels_iff_re_zero` with `MirrorClassInvolution.mirror_fixes_iff_re_zero`: the one
kind on which mirror-related sources compose to nothing is the one kind the mirror involution does
not move. The two facts are proved independently of each other. -/
theorem sync_iff_mirror_fixed_kind :
    ∀ q ∈ units,
      (bilateral q = one ↔
        RET.Neuro.MirrorClassInvolution.classOf (mul negOne q)
          = RET.Neuro.MirrorClassInvolution.classOf q) := by
  intro q hq
  rw [RET.Neuro.MirrorClassInvolution.mirror_fixes_iff_re_zero q hq,
    mirror_partner_cancels_iff_re_zero q hq]

/-! ## §3 — on every other kind the residue is graded, not absent -/

/-- **REAL — the bilateral residue is the mirror on the central kinds.** For `q` of order 1 or 2 the
composite is `−1` itself: the widest gate, `½`. Two mirror-related sources on a central kind produce
maximal disruption. -/
theorem bilateral_central_is_mirror :
    ∀ q ∈ units, (order q = 1 ∨ order q = 2) → bilateral q = negOne := by decide

/-- **REAL — the bilateral residue has order 6 on the axial kinds.** For `q` of order 3 or 6 the
composite is an order-6 element: gate width `⅙`, the narrowest nonzero gate. -/
theorem bilateral_axial_has_order_six :
    ∀ q ∈ units, (order q = 3 ∨ order q = 6) → order (bilateral q) = 6 := by decide

/-- **REAL — the residue's order is always one of `1, 2, 6`.** So bilateral coincidence is silent
(order 1, the mediator), maximally disruptive (order 2, the centre), or minimally disruptive
(order 6, the axial kinds) — and there is no fourth possibility. -/
theorem mirror_partner_residue_order :
    ∀ q ∈ units, order (bilateral q) ∈ [1, 2, 6] := by decide

/-! ## §4 — the synchrony channel occupies the three coordinate axes -/

open RET.Neuro.TwoTAxisCount (canonAxis axial coordAxes axes imZero)

/-- The axes carried by the cancelling class. -/
def syncAxes : List (ℤ × ℤ × ℤ) :=
  ((units.filter (fun q => decide (bilateral q = one))).map canonAxis).dedup

/-- **REAL — the synchrony class carries exactly three axes, and they are the coordinate axes.**
The six order-4 elements are `±i, ±j, ±k`. So bilateral synchrony is available on three of the seven
channels and on none of the four body-diagonal ones. -/
theorem sync_axes_are_coordinate : syncAxes.length = 3 ∧ syncAxes = coordAxes := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **REAL — every element of the synchrony class carries an axis.** It is a channel in the sense
`TwoTAxisCount.commutes_iff_parallel` earns, unlike the centre. -/
theorem sync_class_is_axial :
    ∀ q ∈ units, bilateral q = one → imZero q = false := by decide

/-! ## §5 — the width, and the cost of a standing identification -/

/-- **REAL — the synchrony class has gate width `¼`, and `¼` is the mirror's fixed width.** From
`MirrorSectorsOfModulation.fixed_sector_width`: the class the mirror does not move on kinds is the
class the mirror does not move on widths. -/
theorem sync_class_width (q : HQ) (hq : q ∈ units) (hs : bilateral q = one) :
    width (reR q) = 1 / 4 ∧ width (- reR q) = width (reR q) :=
  fixed_sector_width q hq ((mirror_partner_cancels_iff_re_zero q hq).mp hs)

/-- **REAL (re-exported) — a standing identification of mirror partners costs half the repertoire.**
`MirrorBlindIdentification.quotient_card`: identifying `q` with `−q` leaves 12 of the 24, and
`gate_pair` says what is thereby identified is a rung apart from itself — closure with the mirror. So
mirror poles cannot be held identified; the composition must be an event on the one class where it
is free. -/
theorem standing_identification_halves_capacity :
    RET.Neuro.MirrorBlindIdentification.quotientReps.length = 12 ∧ units.length = 12 + 12 :=
  RET.Neuro.MirrorBlindIdentification.quotient_card

/-! ## §6 — capstone -/

/-- **REAL (assembled) — mirror poles compose freely on exactly one channel.**
(i) A modulation and its mirror partner compose to the identity exactly on the order-4 /
vanishing-real-part class, which is exactly the class the mirror involution fixes.
(ii) That class has six elements, carries exactly the three coordinate axes, and has gate width `¼` —
independently the unique fixed point of the mirror's action on widths.
(iii) On every other kind the composite is not the identity: the mirror itself on the central kinds
(width `½`) and an order-6 element on the axial kinds (width `⅙`); the residue's order is always one
of `1, 2, 6`.
(iv) A standing identification of the two poles would halve the repertoire, so the composition is
available as an event and not as a state. -/
theorem mirror_pole_synchrony :
    (∀ q ∈ units, (bilateral q = one ↔ order q = 4)) ∧
    (∀ q ∈ units, (bilateral q = one ↔ q.a = 0)) ∧
    ((units.filter (fun q => decide (bilateral q = one))).length = 6) ∧
    (syncAxes.length = 3 ∧ syncAxes = coordAxes) ∧
    (∀ q ∈ units, (order q = 1 ∨ order q = 2) → bilateral q = negOne) ∧
    (∀ q ∈ units, (order q = 3 ∨ order q = 6) → order (bilateral q) = 6) ∧
    (∀ q ∈ units, order (bilateral q) ∈ [1, 2, 6]) ∧
    (RET.Neuro.MirrorBlindIdentification.quotientReps.length = 12) :=
  ⟨mirror_partner_cancels_iff_order_four, mirror_partner_cancels_iff_re_zero, sync_class_card,
   sync_axes_are_coordinate, bilateral_central_is_mirror, bilateral_axial_has_order_six,
   mirror_partner_residue_order, standing_identification_halves_capacity.1⟩

/-! ## Axiom footprint -/

#print axioms mirror_partner_cancels_iff_order_four
#print axioms mirror_partner_cancels_iff_re_zero
#print axioms sync_class_card
#print axioms sync_iff_mirror_fixed_kind
#print axioms bilateral_central_is_mirror
#print axioms bilateral_axial_has_order_six
#print axioms mirror_partner_residue_order
#print axioms sync_axes_are_coordinate
#print axioms sync_class_is_axial
#print axioms sync_class_width
#print axioms mirror_pole_synchrony

end RET.Neuro.MirrorPoleSynchrony
