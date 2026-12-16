/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.MirrorClassInvolution — the mirror permutes the seven classes as 1 fixed + 3 pairs

Conjugate elements are the same modulation seen in a different frame, so the *kinds* of
modulation are the conjugacy classes. There are seven of them, and the centre `−1` acts on
that set of seven by multiplication. The action is not free:

  > **exactly one class is fixed by the mirror — the one with vanishing real part (order 4,
  > six elements) — and the remaining six fall into three transposed pairs.**

So the mirror does not merely sit inside the group; it organises the group's own type
structure, with a single fixed point. The fixed class is the one kind of modulation for which
a modulation and its mirror partner are the same kind.

## What is proved (0-sorry, no `native_decide`)

  * `num_classes` — exactly 7 conjugacy classes;
  * `mirror_fixes_iff_re_zero` — a class is fixed by the mirror ⟺ its real part vanishes;
  * `fixed_class_size` / `fixed_class_order` — that class has 6 elements, all of order 4;
  * `mirror_involutive` — multiplication by `−1` is an involution, so the six non-fixed
    classes are paired: 7 = 1 + 2·3.
-/

import RET.Neuro.TwoTGateWidths
import Mathlib.Tactic

namespace RET.Neuro.MirrorClassInvolution

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths

/-- Conjugation of `x` by `h`. -/
def conjBy (h x : HQ) : HQ := mul (mul h x) (conj h)

/-- The conjugacy class of `x`, listed in the canonical order of `units`. -/
def classOf (x : HQ) : List HQ :=
  let orb := units.map (fun h => conjBy h x)
  units.filter (fun y => orb.contains y)

/-- The distinct conjugacy classes. -/
def classReps : List (List HQ) := (units.map classOf).dedup

/-! ## §1 — seven kinds of modulation -/

/-- **REAL — there are exactly seven conjugacy classes.** -/
theorem num_classes : classReps.length = 7 := by decide

/-- **REAL — the class sizes are two singletons, four fours and one six.** -/
theorem class_sizes :
    (classReps.filter (fun c => decide (c.length = 1))).length = 2 ∧
    (classReps.filter (fun c => decide (c.length = 4))).length = 4 ∧
    (classReps.filter (fun c => decide (c.length = 6))).length = 1 := by decide

/-! ## §2 — the mirror's action on the seven -/

/-- **REAL — multiplication by the centre is an involution.** So its action on the set of
classes is an involution, and every class is either fixed or paired with exactly one other. -/
theorem mirror_involutive : ∀ x ∈ units, mul negOne (mul negOne x) = x := by decide

/-- **REAL — a class is fixed by the mirror exactly when its real part vanishes.** This is
the unique fixed point of the involution: the modulations for which `q` and `−q` are the
same *kind*. -/
theorem mirror_fixes_iff_re_zero :
    ∀ x ∈ units, (classOf (mul negOne x) = classOf x ↔ x.a = 0) := by decide

/-- **REAL — the fixed class has six elements.** -/
theorem fixed_class_size : (units.filter (fun x => decide (x.a = 0))).length = 6 := by decide

/-- **REAL — every element of the fixed class has order 4.** -/
theorem fixed_class_order : ∀ x ∈ units, x.a = 0 → order x = 4 := by decide

/-- **REAL — every other class is moved.** With `mirror_involutive`, the six non-fixed
classes are therefore paired: `7 = 1 + 2·3`. -/
theorem others_moved : ∀ x ∈ units, x.a ≠ 0 → classOf (mul negOne x) ≠ classOf x := by
  intro x hx hne heq
  exact hne ((mirror_fixes_iff_re_zero x hx).mp heq)

/-! ## §3 — capstone -/

/-- **REAL (assembled) — seven classes, one fixed by the mirror, six paired.** The fixed
class is the vanishing-real-part class: six elements, all of order 4. Multiplication by the
centre is an involution, so the remaining six classes form three transpositions and the
count decomposes as `7 = 1 + 2·3`. -/
theorem mirror_class_involution :
    classReps.length = 7 ∧
    (∀ x ∈ units, mul negOne (mul negOne x) = x) ∧
    (∀ x ∈ units, (classOf (mul negOne x) = classOf x ↔ x.a = 0)) ∧
    (units.filter (fun x => decide (x.a = 0))).length = 6 ∧
    (∀ x ∈ units, x.a = 0 → order x = 4) :=
  ⟨num_classes, mirror_involutive, mirror_fixes_iff_re_zero, fixed_class_size,
   fixed_class_order⟩

#print axioms num_classes
#print axioms mirror_fixes_iff_re_zero
#print axioms fixed_class_order
#print axioms mirror_class_involution

end RET.Neuro.MirrorClassInvolution
