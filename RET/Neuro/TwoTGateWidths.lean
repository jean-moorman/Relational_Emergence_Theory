/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoTGateWidths — the real part alone fixes the order, and the order IS the width

On the phase circle a deck coordinate `D` carries holonomy `e^{2πiD}`, so a unit quaternion
of half-angle `θ` shifts `D` by `θ/2π`. For an element of `2T` the half-angle is fixed by the
real part (`Re q = cos θ`), so:

  > **the real part determines the order, and an element of order `n` shifts `D` by exactly
  > `1/n`** — stated here without inverse trigonometry, as `cos (2π·(1/n)) = Re q`.

Consequently the admissible shifts are the unit fractions `1/n` for `n ∈ {1,2,3,4,6}` and no
others: `2T` has **no element of order 5 and none of order 7**, so a rung admits partitions
into 2, 3, 4 or 6 equal steps and into no other number.

## What is proved (0-sorry, no `native_decide`)

  * `order_mem` / `orders_attained` — the orders realised are exactly `{1,2,3,4,6}`;
  * `no_order_five`, `no_order_seven` — the two absences, decided;
  * `re_determines_order` — equal real parts force equal orders;
  * `gate_width_cos` — `cos (2π·(1/order q)) = Re q`: the shift of an order-`n` element is
    `1/n`, exactly. The five widths are `1, 1/2, 1/3, 1/4, 1/6`.

The trigonometric half is genuine analysis (`Real.cos_two_pi`, `cos_pi`, `cos_pi_div_two`,
`cos_pi_div_three`, `cos_pi_sub`); the group half is decided. No domain reading is asserted.
-/

import RET.Neuro.BinaryTetrahedralUnits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace RET.Neuro.TwoTGateWidths

open RET.Neuro.BinaryTetrahedralUnits
open Real

/-- Multiplicative order, by bounded iteration (the group has 24 elements, so 25 is ample). -/
def orderFrom : ℕ → HQ → HQ → ℕ
  | 0, _, _ => 0
  | (fuel + 1), x, cur => if cur = one then 1 else 1 + orderFrom fuel x (mul cur x)

/-- The order of a unit: least `n ≥ 1` with `x^n = 1`. -/
def order (x : HQ) : ℕ := orderFrom 25 x x

/-- The real part of the represented quaternion (coordinates are stored doubled). -/
noncomputable def reR (x : HQ) : ℝ := (x.a : ℝ) / 2

/-! ## §1 — which orders occur -/

/-- **REAL — every unit has order in `{1,2,3,4,6}`.** -/
theorem order_mem : ∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6] := by decide

/-- **REAL — each of those orders is attained.** -/
theorem orders_attained : ∀ n ∈ [1, 2, 3, 4, 6], ∃ q ∈ units, order q = n := by decide

/-- **REAL — there is no element of order 5.** A rung admits no partition into five equal
modulation steps. -/
theorem no_order_five : ∀ q ∈ units, order q ≠ 5 := by decide

/-- **REAL — there is no element of order 7.** -/
theorem no_order_seven : ∀ q ∈ units, order q ≠ 7 := by decide

/-! ## §2 — the real part alone fixes the order -/

/-- **REAL — equal real parts force equal orders.** The order is a function of `Re` alone,
which is why one number reads off the gate. -/
theorem re_determines_order :
    ∀ x ∈ units, ∀ y ∈ units, x.a = y.a → order x = order y := by decide

/-- **REAL — the possible real parts, doubled, are exactly `{2, 1, 0, −1, −2}`.** -/
theorem re_values : ∀ q ∈ units, q.a ∈ [2, 1, 0, -1, -2] := by decide

/-! ## §3 — the width: an order-`n` element shifts `D` by exactly `1/n` -/

/-- The `(order, doubled real part)` pairs that actually occur. -/
theorem order_re_pairs :
    ∀ q ∈ units, (order q, q.a) ∈ [((1:ℕ), (2:ℤ)), (2, -2), (3, -1), (4, 0), (6, 1)] := by
  decide

private theorem cos_case_one : Real.cos (2 * π * (1 / (1 : ℝ))) = (2 : ℝ) / 2 := by
  norm_num [Real.cos_two_pi]

private theorem cos_case_two : Real.cos (2 * π * (1 / (2 : ℝ))) = (-2 : ℝ) / 2 := by
  have : 2 * π * (1 / (2 : ℝ)) = π := by ring
  rw [this, Real.cos_pi]; norm_num

private theorem cos_case_three : Real.cos (2 * π * (1 / (3 : ℝ))) = (-1 : ℝ) / 2 := by
  have h : 2 * π * (1 / (3 : ℝ)) = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private theorem cos_case_four : Real.cos (2 * π * (1 / (4 : ℝ))) = (0 : ℝ) / 2 := by
  have : 2 * π * (1 / (4 : ℝ)) = π / 2 := by ring
  rw [this, Real.cos_pi_div_two]; norm_num

private theorem cos_case_six : Real.cos (2 * π * (1 / (6 : ℝ))) = (1 : ℝ) / 2 := by
  have : 2 * π * (1 / (6 : ℝ)) = π / 3 := by ring
  rw [this, Real.cos_pi_div_three]

/-- **REAL — the gate width of an order-`n` element is exactly `1/n`.** Stated without
inverse trigonometry: the shift `w` satisfies `cos (2π w) = Re q`, and `w = 1/order q`
solves it. So the admissible shifts are `1, 1/2, 1/3, 1/4, 1/6` — the unit fractions of the
orders that occur, and no others (`no_order_five`, `no_order_seven`). -/
theorem gate_width_cos :
    ∀ q ∈ units, Real.cos (2 * π * (1 / (order q : ℝ))) = reR q := by
  intro q hq
  have h := order_re_pairs q hq
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at h
  unfold reR
  rcases h with ⟨ho, ha⟩ | ⟨ho, ha⟩ | ⟨ho, ha⟩ | ⟨ho, ha⟩ | ⟨ho, ha⟩ <;>
    rw [ho, ha] <;> push_cast
  · exact cos_case_one
  · exact cos_case_two
  · exact cos_case_three
  · exact cos_case_four
  · exact cos_case_six

/-! ## §4 — capstone -/

/-- **REAL (assembled) — `Re` fixes the order, the order fixes the width, and the widths are
the five unit fractions.** Orders realised are exactly `{1,2,3,4,6}`; none is 5 or 7; equal
real parts force equal orders; and an order-`n` element shifts the deck coordinate by `1/n`. -/
theorem two_t_gate_widths :
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    (∀ q ∈ units, order q ≠ 7) ∧
    (∀ x ∈ units, ∀ y ∈ units, x.a = y.a → order x = order y) ∧
    (∀ q ∈ units, Real.cos (2 * π * (1 / (order q : ℝ))) = reR q) :=
  ⟨order_mem, no_order_five, no_order_seven, re_determines_order, gate_width_cos⟩

#print axioms order_mem
#print axioms no_order_five
#print axioms re_determines_order
#print axioms gate_width_cos
#print axioms two_t_gate_widths

end RET.Neuro.TwoTGateWidths
