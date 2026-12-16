/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoTAxisCount — the 24 units carry exactly SEVEN axes, splitting 3 + 4

A unit quaternion is an axis and an angle, and nothing else. Among the 24 Hurwitz units the
two central elements `±1` carry no axis at all; the remaining 22 carry **exactly seven**
distinct axes (up to sign): the 3 coordinate directions `i, j, k`, and the 4 body diagonals
`(±1 ± 1 ± 1)/√3`.

The count is not a labelling convention, because the axis is what the group's own
non-commutativity partitions by:

  > **two non-central units commute iff their axes are parallel** (`commutes_iff_parallel`).

So "axis" is the equivalence class of units that compose order-independently — the partition
`ν` supplies and `η` cannot — and there are seven of them.

## What is proved (all `decide`, 0-sorry, no `native_decide`)

  * `axis_count` — exactly 7 distinct axes;
  * `axis_split` — 3 coordinate + 4 body-diagonal;
  * `parallel_iff_canon` — the canonical form really is the parallelism class (cross product);
  * `commutes_iff_parallel` — parallel axes ⟺ commuting, on the non-central units;
  * `central_no_axis` — `±1` are exactly the units with vanishing imaginary part.

No claim is made here about what a channel is in any domain; only that there are seven, and
that seven is the count of commuting-classes.
-/

import RET.Neuro.BinaryTetrahedralUnits
import Mathlib.Tactic

namespace RET.Neuro.TwoTAxisCount

open RET.Neuro.BinaryTetrahedralUnits

/-- Vanishing imaginary part — the central elements. -/
def imZero (x : HQ) : Bool := (x.b = 0) && (x.c = 0) && (x.d = 0)

/-- Axes are directions, so a sign convention picks one representative per `±` pair:
negate unless the first nonzero imaginary coordinate is positive. -/
def canonAxis (x : HQ) : ℤ × ℤ × ℤ :=
  if 0 < x.b ∨ (x.b = 0 ∧ 0 < x.c) ∨ (x.b = 0 ∧ x.c = 0 ∧ 0 < x.d)
  then (x.b, x.c, x.d) else (-x.b, -x.c, -x.d)

/-- Parallel imaginary parts: the cross product vanishes. This is the coordinate-free
statement that two units share an axis. -/
def parallel (x y : HQ) : Bool :=
  (x.c * y.d - x.d * y.c = 0) && (x.d * y.b - x.b * y.d = 0) && (x.b * y.c - x.c * y.b = 0)

/-- The non-central units — those that carry an axis. -/
def axial : List HQ := units.filter (fun x => !imZero x)

/-- The distinct axes. -/
def axes : List (ℤ × ℤ × ℤ) := (axial.map canonAxis).dedup

/-! ## §1 — the central elements are exactly those without an axis -/

/-- **REAL — `±1` are exactly the units with vanishing imaginary part.** -/
theorem central_no_axis : ∀ x ∈ units, imZero x = true ↔ (x = one ∨ x = negOne) := by decide

theorem axial_card : axial.length = 22 := by decide

/-! ## §2 — the canonical form IS the parallelism class -/

/-- **REAL — same canonical axis ⟺ parallel imaginary parts.** The sign convention is not
doing the work: it agrees with the cross-product test on every pair of axial units. -/
theorem parallel_iff_canon :
    ∀ x ∈ axial, ∀ y ∈ axial, (parallel x y = true ↔ canonAxis x = canonAxis y) := by decide

/-! ## §3 — the axis is the COMMUTING partition -/

/-- **REAL — two axial units commute exactly when their axes are parallel.** This is what
makes "axis" a derived notion rather than a label: it is the partition of the units into
classes that compose order-independently. Non-commutativity (ν) is what creates the
partition; at η there is nothing to partition. -/
theorem commutes_iff_parallel :
    ∀ x ∈ axial, ∀ y ∈ axial, (mul x y = mul y x ↔ parallel x y = true) := by decide

/-! ## §4 — the count -/

/-- **REAL — there are exactly SEVEN axes.** -/
theorem axis_count : axes.length = 7 := by decide

/-- Axes with exactly one nonzero coordinate (the coordinate directions). -/
def coordAxes : List (ℤ × ℤ × ℤ) :=
  axes.filter (fun v => decide (v.1 = 0 ∧ v.2.1 = 0) || decide (v.1 = 0 ∧ v.2.2 = 0)
                        || decide (v.2.1 = 0 ∧ v.2.2 = 0))

/-- **REAL — the seven split as 3 coordinate + 4 body-diagonal.** -/
theorem axis_split : coordAxes.length = 3 ∧ (axes.length - coordAxes.length) = 4 := by decide

/-! ## §5 — capstone -/

/-- **REAL (assembled) — exactly seven axes, and the axis is the commuting partition.**
The two central units carry no axis; the other 22 carry seven distinct axes (3 coordinate,
4 body-diagonal); the canonical form agrees with the cross-product parallelism test; and
parallelism is exactly commutation. -/
theorem two_t_axis_count :
    axes.length = 7 ∧
    (coordAxes.length = 3 ∧ (axes.length - coordAxes.length) = 4) ∧
    (∀ x ∈ axial, ∀ y ∈ axial, (mul x y = mul y x ↔ parallel x y = true)) ∧
    (∀ x ∈ units, imZero x = true ↔ (x = one ∨ x = negOne)) :=
  ⟨axis_count, axis_split, commutes_iff_parallel, central_no_axis⟩

#print axioms axis_count
#print axioms axis_split
#print axioms commutes_iff_parallel
#print axioms two_t_axis_count

end RET.Neuro.TwoTAxisCount
