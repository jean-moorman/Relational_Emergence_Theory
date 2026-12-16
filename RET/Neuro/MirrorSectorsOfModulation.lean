/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.MirrorSectorsOfModulation — the mirror acts on gate widths as `w ↦ ½ − w`, and the
  modulation repertoire splits by orientation as `9 + 6 + 9`

`MirrorBlindIdentification` proves the mirror partner sits half a rung away on the *deck*
coordinate. Read on the **width** — the principal gate `w = arccos r / 2π` of
`ReturnLegConfinement` — the same fact says something sharper, because `arccos (−r) = π − arccos r`
is unconditional:

  > **the mirror carries a gate of width `w` to a gate of width `½ − w`** (`width_mirror`).

That is an involution on `[0, ½]`, the interval `width_le_half` already confines every gate to, and
it has **exactly one fixed point, `¼`** (`width_mirror_fixed_iff_quarter`). So the mediator's
quarter-width is not one admissible value among the five: it is the unique width the mirror cannot
move, and `re_zero_iff_width_quarter` identifies it with the vanishing-real-part class — the class
`MirrorClassInvolution` independently shows is the unique mirror-fixed *conjugacy* class. Two routes
to one object, and neither mentions the other.

Underneath, the group's real parts sort the 24 into three orientation sectors:

  | sector | `Re q` | count | orders | widths |
  |---|---|---|---|---|
  | preserving | `> 0` | 9 | 1, 6 | 0, ⅙ |
  | **fixed** | `= 0` | **6** | 4 | **¼** |
  | reversing | `< 0` | 9 | 3, 2 | ⅓, ½ |

The reversing sector is what a non-reinforcing contribution can be, and it is not homogeneous: it
carries the axis-free centre (one element, the widest gate) and eight **axial** elements of order 3
(`reversing_axial_carry_axes`), which by `TwoTAxisCount.commutes_iff_parallel` are channels while the
centre provably is not. So "the reversing sector" is already two structurally distinct things, before
any domain reading.

## What is proved (0-sorry, no `native_decide`)

  * `width_mirror` — `width (−r) = ½ − width r`, for **every** real `r`, no membership needed;
  * `width_mirror_involutive`, `width_mirror_fixed_iff_quarter` — the involution and its unique
    fixed point;
  * `sector_counts` — `9 + 6 + 9`, decided over the constructed units;
  * `preserving_orders`, `fixed_orders`, `reversing_orders` — which orders occupy which sector;
  * `re_zero_iff_width_quarter` — the fixed width is exactly the vanishing-real-part class;
  * `centre_is_axis_free` / `reversing_axial_carry_axes` — the reversing sector's two kinds.

No domain reading is asserted: every statement is about `2T` and about `arccos`.
-/

import RET.Neuro.ReturnLegConfinement
import RET.Neuro.MirrorClassInvolution
import RET.Neuro.TwoTAxisCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

namespace RET.Neuro.MirrorSectorsOfModulation

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.ReturnLegConfinement (width width_le_half width_nonneg principal_width_eq_inv_order)
open Real

/-! ## §1 — the mirror's action on the width is `w ↦ ½ − w` -/

/-- **REAL — the mirror carries a gate of width `w` to a gate of width `½ − w`.** Unconditional in
`r`: `arccos (−r) = π − arccos r`, so negating the real part reflects the width about `¼`. This is
`MirrorBlindIdentification.cos_shift_half` read on the width rather than on the deck. -/
theorem width_mirror (r : ℝ) : width (-r) = 1 / 2 - width r := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  unfold width
  rw [Real.arccos_neg]
  field_simp

/-- **REAL — the width reflection is an involution.** -/
theorem width_mirror_involutive (r : ℝ) : 1 / 2 - (1 / 2 - width r) = width r := by ring

/-- **REAL — the reflection has exactly one fixed point, `¼`.** A gate is carried to itself by the
mirror precisely when it is a quarter of a rung wide. Since `width_le_half` confines every gate
whatsoever to `[0, ½]`, this is the midpoint of the only interval widths occupy. -/
theorem width_mirror_fixed_iff_quarter (r : ℝ) : width (-r) = width r ↔ width r = 1 / 4 := by
  rw [width_mirror]
  constructor <;> intro h <;> linarith

/-- **REAL — the fixed width is exactly the vanishing-real-part class.** `arccos 0 = π/2`, so
`width 0 = ¼`; conversely a quarter width forces `arccos r = π/2`, hence `r = 0`. So the width-side
fixed point and the group-side mirror-fixed class (`MirrorClassInvolution.mirror_fixes_iff_re_zero`)
are the same object, reached without reference to each other. -/
theorem re_zero_iff_width_quarter (r : ℝ) : r = 0 ↔ width r = 1 / 4 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  unfold width
  constructor
  · rintro rfl
    rw [Real.arccos_zero]
    field_simp
    norm_num
  · intro h
    have h2 : Real.arccos r = π / 2 := by
      field_simp at h
      linarith
    exact Real.arccos_eq_pi_div_two.mp h2

/-! ## §2 — the three orientation sectors of the repertoire -/

/-- The orientation-**preserving** sector: positive real part. -/
def preserving : List HQ := units.filter (fun q => decide (0 < q.a))

/-- The mirror-**fixed** sector: vanishing real part. -/
def fixedSector : List HQ := units.filter (fun q => decide (q.a = 0))

/-- The orientation-**reversing** sector: negative real part. -/
def reversing : List HQ := units.filter (fun q => decide (q.a < 0))

/-- **REAL — the repertoire splits `9 + 6 + 9`.** Decided over the constructed group. -/
theorem sector_counts :
    preserving.length = 9 ∧ fixedSector.length = 6 ∧ reversing.length = 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem sectors_exhaust : preserving.length + fixedSector.length + reversing.length = 24 := by
  decide

/-- **REAL — the preserving sector carries orders 1 and 6.** -/
theorem preserving_orders : ∀ q ∈ units, 0 < q.a → order q = 1 ∨ order q = 6 := by decide

/-- **REAL — the fixed sector carries order 4, and nothing else.** -/
theorem fixed_orders : ∀ q ∈ units, q.a = 0 → order q = 4 := by decide

/-- **REAL — the reversing sector carries orders 3 and 2, and nothing else.** So a non-reinforcing
contribution has gate width `⅓` or `½`; there is no other reversing width. -/
theorem reversing_orders : ∀ q ∈ units, q.a < 0 → order q = 3 ∨ order q = 2 := by decide

/-- **REAL — order 2 is attained by exactly one element, order 3 by eight.** The reversing sector is
`1 + 8`, not nine of a kind. -/
theorem reversing_split :
    (units.filter (fun q => decide (q.a < 0) && decide (order q = 2))).length = 1 ∧
    (units.filter (fun q => decide (q.a < 0) && decide (order q = 3))).length = 8 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §3 — the reversing sector is two structurally distinct kinds -/

/-- **REAL — the single order-2 reversing element is the centre, and it carries no axis.**
`TwoTAxisCount.central_no_axis` makes this a structural fact and not a labelling: the centre is
outside the commuting partition, so it is not a channel. -/
theorem centre_is_axis_free :
    ∀ q ∈ units, q.a < 0 → order q = 2 → RET.Neuro.TwoTAxisCount.imZero q = true := by decide

/-- **REAL — every order-3 reversing element carries an axis.** These are channels in the sense
`TwoTAxisCount.commutes_iff_parallel` earns: they lie in the commuting partition, so which one acts
carries content. The centre does not. -/
theorem reversing_axial_carry_axes :
    ∀ q ∈ units, q.a < 0 → order q = 3 → RET.Neuro.TwoTAxisCount.imZero q = false := by decide

/-- **REAL — so the reversing sector splits into exactly one axis-free element and eight axial
ones.** A non-reinforcing contribution is either the axis-free centre (width `½`, commuting with
every modulation) or an axial order-3 element (width `⅓`, lying in one of the seven classes). -/
theorem reversing_is_centre_plus_axial :
    (reversing.filter (fun q => RET.Neuro.TwoTAxisCount.imZero q)).length = 1 ∧
    (reversing.filter (fun q => !RET.Neuro.TwoTAxisCount.imZero q)).length = 8 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §4 — the widths, sector by sector -/

/-- **REAL — the reversing widths are exactly `½` (the centre) and `⅓` (the axial class).**
Instantiating `principal_width_eq_inv_order` at the two orders the sector admits. -/
theorem reversing_widths (q : HQ) (hq : q ∈ units) (hneg : q.a < 0) :
    width (reR q) = 1 / 2 ∨ width (reR q) = 1 / 3 := by
  rcases reversing_orders q hq hneg with h | h
  · right
    have h1 : order q ≠ 1 := by rw [h]; norm_num
    rw [principal_width_eq_inv_order q hq h1, h]; norm_num
  · left
    have h1 : order q ≠ 1 := by rw [h]; norm_num
    rw [principal_width_eq_inv_order q hq h1, h]; norm_num

/-- **REAL — the fixed sector's width is `¼`, the mirror's fixed point.** Two routes meet: the
element has order 4 so its principal width is `1/4`, and `¼` is independently the unique width the
mirror reflection `w ↦ ½ − w` leaves alone. -/
theorem fixed_sector_width (q : HQ) (hq : q ∈ units) (hz : q.a = 0) :
    width (reR q) = 1 / 4 ∧ width (- reR q) = width (reR q) := by
  have h4 : order q = 4 := fixed_orders q hq hz
  have h1 : order q ≠ 1 := by rw [h4]; norm_num
  have hw : width (reR q) = 1 / 4 := by
    rw [principal_width_eq_inv_order q hq h1, h4]; norm_num
  exact ⟨hw, (width_mirror_fixed_iff_quarter (reR q)).mpr hw⟩

/-! ## §5 — capstone -/

/-- **REAL (assembled) — the mirror reflects widths about `¼`, and the repertoire is `9 + 6 + 9`.**
(i) `width (−r) = ½ − width r` for every real `r`, an involution on the interval `[0, ½]` every gate
occupies, with unique fixed point `¼`; and that fixed width is exactly the vanishing-real-part class.
(ii) The 24 split by orientation as `9` preserving (orders 1, 6), `6` fixed (order 4), `9` reversing
(orders 3, 2).
(iii) The reversing sector is not homogeneous: one axis-free element (the centre, width `½`) and
eight axial ones (order 3, width `⅓`), and only the latter lie in the commuting partition. -/
theorem mirror_sectors_of_modulation :
    (∀ r : ℝ, width (-r) = 1 / 2 - width r) ∧
    (∀ r : ℝ, width (-r) = width r ↔ width r = 1 / 4) ∧
    (∀ r : ℝ, r = 0 ↔ width r = 1 / 4) ∧
    (preserving.length = 9 ∧ fixedSector.length = 6 ∧ reversing.length = 9) ∧
    (∀ q ∈ units, q.a < 0 → order q = 3 ∨ order q = 2) ∧
    (∀ q ∈ units, q.a = 0 → order q = 4) ∧
    ((reversing.filter (fun q => RET.Neuro.TwoTAxisCount.imZero q)).length = 1 ∧
      (reversing.filter (fun q => !RET.Neuro.TwoTAxisCount.imZero q)).length = 8) :=
  ⟨width_mirror, width_mirror_fixed_iff_quarter, re_zero_iff_width_quarter,
   sector_counts, reversing_orders, fixed_orders, reversing_is_centre_plus_axial⟩

/-! ## Axiom footprint -/

#print axioms width_mirror
#print axioms width_mirror_fixed_iff_quarter
#print axioms re_zero_iff_width_quarter
#print axioms sector_counts
#print axioms reversing_orders
#print axioms reversing_split
#print axioms centre_is_axis_free
#print axioms reversing_axial_carry_axes
#print axioms reversing_widths
#print axioms fixed_sector_width
#print axioms mirror_sectors_of_modulation

end RET.Neuro.MirrorSectorsOfModulation
