/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SignedStepFromOrder — the modulation's step is a signed torsion label read off its own
  order, and the `arccos` width is the shadow that loses the sign

`ReturnLegConfinement` defines `width r = arccos r / 2π` and `principal_width_eq_inv_order` proves it
equals `1 / order q` on the group. That theorem is usually read as "the width is `1/order`". It is
better read the other way round: the count is the content and the `arccos` is a presentation of it,
because the presentation is **lossy and requires a branch choice**.

The real part of a unit quaternion is the *cosine* of its rotation angle, and `cos θ = cos (−θ)`.
So the real part cannot see direction, and inverting it needs a branch — `arccos` takes the
principal one, `[0, π]`. That branch selection is a menu plus a selector (Principle XI), and what the
selector discards is exactly the distinction between a modulation and its inverse. The blindness is
not a side effect of the import; it *is* the import.

## The native object

Compose `q` with itself until it closes: that is `order q`, defined in `TwoTGateWidths` by literal
iteration, with no analysis anywhere. One composition therefore covers exactly one `order q`-th of the
return. The signed object is the element's **step**, and it is a torsion point of the phase circle:

  > `step q = ±1 / order q`, with the sign carried by which of the two generators `q` is
  > (`stepSign`), and the whole label killed by `order q` (`step_torsion`).

Written over the common denominator `12` — the exponent of the group, `lcm {1,2,3,4,6}`, which is
also the order of the rotation group the modulations project to — every step is an integer and the
circle is `ZMod 12`:

  | order | `step12` | as a fraction | signed? |
  |---|---|---|---|
  | 1 | `12 ≡ 0` | `0` | no — the identity |
  | 2 | `6` | `½` | **no — its own negative** |
  | 3 | `±4` | `±⅓` | yes |
  | 4 | `±3` | `±¼` | yes |
  | 6 | `±2` | `±⅙` | yes |

**The circle is forced, not a convenience.** `step_conj` — the inverse reverses the step — is *false*
over `ℚ` and true in `ZMod 12`, and it fails over `ℚ` at exactly two elements: the identity (`1`
versus `−1`) and the centre (`½` versus `−½`). Those two are exactly the self-inverse elements. So
the quotient that makes the law hold is the same quotient that makes the centre directionless
(`step_self_negative_iff_central`), and neither is put in by hand.

## Three consequences

**The `½` bound stops being analysis.** `width_le_half` currently rests on `Real.arccos_le_pi`.
Natively it is `magnitude_le_half`: the smallest non-trivial order is `2`, so `|step| ≤ 6/12 = ½`.
No `π`, no `arccos`, nothing transcendental — and read on *accumulated* displacement it says
something better than a bound, since `6` is its own negative in `ZMod 12`: you cannot be more than
half a cycle from closure **in a definite direction**, because past halfway you are nearer coming the
other way. That is what the mirror is, and why it is the maximal-tension point.

**`arccos` is demoted.** `real_part_is_cos_of_step` shows the real part is the cosine of the *signed*
step, and `cos_cannot_see_the_sign` shows the cosine identifies a modulation with its inverse. So the
shipped `gate_width_cos` is the projection ℤ/12 → circle → real part, and `arccos` was trying to
invert its lossy last leg. The native content never passes through the real part at all.

**"Width" is the wrong word.** The object is a **step**, not a span: how far around its own cycle one
application carries the target, and in which direction. Signed, discrete, rational.

## Scope

What is fixed by the group is that the `22` non-central elements split `11 + 11` with exactly one of
each inverse pair on each side (`sign_splits_each_pair`), and that the `2` central elements are
outside the split. *Which* side is which needs a reference direction, and no such direction exists
inside the group — it is supplied by the domain (the intrinsic advance of the deck coordinate, which
GPN-strong forbids from being externally driven). `stepSign` fixes it by the axis convention
`TwoTAxisCount.canonAxis` already uses; the theorems below are invariant under flipping that
convention on any channel.
-/

import RET.Neuro.ReturnLegConfinement
import RET.Neuro.TwoTAxisCount
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SignedStepFromOrder

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis)
open RET.Neuro.ReturnLegConfinement (width)
open Real

/-! ## §1 — the sign: which of the two generators -/

/-- The **step sign**: `+1` when the element's imaginary part is the channel's canonical
representative, `−1` when it is the opposite one. The two members of an inverse pair share an axis
and differ exactly here. Central elements have no imaginary part and take `+1` vacuously; §3 shows
their label is its own negative anyway, so the choice cannot matter. -/
def stepSign (q : HQ) : ℤ := if canonAxis q = (q.b, q.c, q.d) then 1 else -1

theorem stepSign_values : ∀ q ∈ units, stepSign q = 1 ∨ stepSign q = -1 := by decide

/-- **REAL — the inverse flips the sign on every axial element.** `conj` negates the imaginary part
while `canonAxis` is unchanged, so the two members of a pair sit on opposite sides. -/
theorem stepSign_conj_axial : ∀ q ∈ units, imZero q = false → stepSign (conj q) = - stepSign q := by
  decide

/-- **REAL — and the central elements are their own inverse**, so no flip is available there. -/
theorem conj_central : ∀ q ∈ units, imZero q = true → conj q = q := by decide

/-! ## §2 — the step, over the group's exponent -/

/-- **REAL — every order divides `12`.** So `12` is a common denominator for every step: it is the
exponent of the group, `lcm {1,2,3,4,6}`. -/
theorem order_dvd_twelve : ∀ q ∈ units, (order q : ℤ) ∣ 12 := by decide

/-- The **step, in twelfths of a return**: `±12/order`. -/
def step12 (q : HQ) : ℤ := stepSign q * (12 / (order q : ℤ))

/-- **REAL — the step's magnitude is exactly one `order`-th of a return.** `|step12| · order = 12`,
which is `|step| = 1/order` cleared of denominators. This is the whole magnitude content, and it is
pure counting: no angle, no cosine, no `π`. -/
theorem step12_magnitude : ∀ q ∈ units, (step12 q).natAbs * order q = 12 := by decide

theorem step12_mul_order : ∀ q ∈ units, step12 q * (order q : ℤ) = 12 * stepSign q := by decide

/-- **REAL — the steps that occur.** -/
theorem step12_values : ∀ q ∈ units, step12 q ∈ [12, 6, 4, -4, 3, -3, 2, -2] := by decide

/-! ## §3 — the step lives on the circle, and that is forced -/

/-- The step as a point of the phase circle's `12`-torsion. -/
def stepClass (q : HQ) : ZMod 12 := (step12 q : ZMod 12)

/-- **REAL — the inverse reverses the step.** On the circle, and only on the circle: over `ℚ` this
statement is *false*, and it fails at exactly the identity (`1` against `−1`) and the centre (`½`
against `−½`). Those two are precisely the self-inverse elements, so the quotient that makes the law
hold is the same one that makes them directionless. -/
theorem step_conj : ∀ q ∈ units, stepClass (conj q) = - stepClass q := by decide

/-- **REAL — a step is its own negative exactly at the centre.** `1/n = −1/n` on the circle iff
`n ∣ 2`, so the elements with no direction are exactly the identity and the mirror — which are
exactly the two central elements, exactly the two self-inverse ones, and exactly the two that carry
no axis. Four descriptions, one pair, and the circle produced it rather than being told. -/
theorem step_self_negative_iff_central :
    ∀ q ∈ units, (stepClass q = - stepClass q ↔ (q = one ∨ q = negOne)) := by decide

/-- **REAL — the step is torsion of its own order.** `order q` applications return to zero, which is
`EInvariantAddCircle`'s label condition at the modulation group. -/
theorem step_torsion : ∀ q ∈ units, (order q) • stepClass q = 0 := by decide

/-- **REAL — and nothing smaller closes it**: the step really is a step of size `1/order`, not of a
proper divisor of it. -/
theorem step_order_is_exact :
    ∀ q ∈ units, ∀ k ∈ List.range (order q), 0 < k → k • stepClass q ≠ 0 := by decide

/-! ## §4 — the split into `11 + 11`, and the reference it needs -/

/-- **REAL — exactly one of each inverse pair has a negative step.** The `22` non-central elements
split `11 + 11`, one from each pair on each side, and the `2` central elements are outside the split
because their label is its own negative. This is what the group fixes; *which* side is which needs a
reference direction, which is not in the group. -/
theorem sign_splits_each_pair :
    ∀ q ∈ units, imZero q = false → (step12 q < 0 ↔ ¬ (step12 (conj q) < 0)) := by decide

theorem split_counts :
    (units.filter (fun q => decide (step12 q < 0))).length = 11 ∧
    (units.filter (fun q => decide (0 < step12 q ∧ imZero q = false))).length = 11 ∧
    (units.filter (fun q => decide (imZero q = true))).length = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §5 — the `½` bound, natively -/

/-- **REAL — every non-identity step is at most half a return, by counting.** The smallest
non-trivial order is `2`, so `|step12| ≤ 6`. This replaces `ReturnLegConfinement.width_le_half`'s
appeal to `Real.arccos_le_pi` with a fact about the group: no `π`, no inverse trigonometry. -/
theorem magnitude_le_half : ∀ q ∈ units, order q ≠ 1 → (step12 q).natAbs ≤ 6 := by decide

/-- **REAL — and half a return is its own negative.** So the bound is not merely a bound: `6` is the
one magnitude at which direction ceases to exist, which is why a displacement cannot exceed half a
cycle *in a definite direction* — past halfway one is nearer coming the other way. -/
theorem half_is_directionless : ((6 : ℤ) : ZMod 12) = - ((6 : ℤ) : ZMod 12) := by decide

/-! ## §6 — the `arccos` width, demoted to a shadow -/

private theorem cast_ne_zero_of_mem (q : HQ) (hq : q ∈ units) : ((order q : ℝ)) ≠ 0 := by
  have h := order_mem q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

/-- The step as a real fraction of one return. -/
noncomputable def stepReal (q : HQ) : ℝ := (step12 q : ℝ) / 12

/-- **REAL — the real fraction is `±1/order`.** -/
theorem stepReal_eq (q : HQ) (hq : q ∈ units) :
    stepReal q = (stepSign q : ℝ) / (order q : ℝ) := by
  have hz : step12 q * (order q : ℤ) = 12 * stepSign q := step12_mul_order q hq
  have hr : (step12 q : ℝ) * (order q : ℝ) = 12 * (stepSign q : ℝ) := by exact_mod_cast hz
  have hne := cast_ne_zero_of_mem q hq
  unfold stepReal
  field_simp
  linarith [hr]

/-- **REAL — the real part is the cosine of the SIGNED step.** So `gate_width_cos` is this statement
with the sign already thrown away: the real part is the last, lossy leg of the projection from the
native label. -/
theorem real_part_is_cos_of_step (q : HQ) (hq : q ∈ units) :
    Real.cos (2 * π * stepReal q) = reR q := by
  rw [stepReal_eq q hq]
  rcases stepSign_values q hq with hs | hs <;> rw [hs]
  · have : (2 : ℝ) * π * ((1 : ℤ) / (order q : ℝ)) = 2 * π * (1 / (order q : ℝ)) := by
      push_cast; ring
    rw [this]; exact gate_width_cos q hq
  · have h1 : (2 : ℝ) * π * (((-1 : ℤ) : ℝ) / (order q : ℝ))
        = -(2 * π * (1 / (order q : ℝ))) := by push_cast; ring
    rw [h1, Real.cos_neg]; exact gate_width_cos q hq

/-- **REAL — the cosine cannot see the sign.** A modulation and its inverse have the same real part,
so every quantity computed from the real part alone — the shipped `width` among them — identifies
them. This is the precise sense in which the `arccos` presentation is blind to the distinction. -/
theorem cos_cannot_see_the_sign (q : HQ) (hq : q ∈ units) :
    Real.cos (2 * π * stepReal (conj q)) = Real.cos (2 * π * stepReal q) := by
  rw [real_part_is_cos_of_step q hq,
      real_part_is_cos_of_step (conj q) (inv_mem q hq)]
  unfold reR
  rfl

/-- **REAL — so the shipped width recovers the magnitude and nothing else.** `width (reR q)` is the
magnitude of the native step; the sign is not recoverable from it, because `conj q` has the same real
part. -/
theorem width_is_the_magnitude_only (q : HQ) (hq : q ∈ units) (h1 : order q ≠ 1) :
    width (reR q) = |stepReal q| ∧ width (reR (conj q)) = width (reR q) := by
  have hmag : |stepReal q| = 1 / (order q : ℝ) := by
    rw [stepReal_eq q hq]
    rcases stepSign_values q hq with hs | hs <;> rw [hs] <;>
      [skip; rw [abs_div]] <;> push_cast
    · rw [abs_div, abs_one, abs_of_pos]
      have := cast_ne_zero_of_mem q hq
      have hp : (0 : ℝ) < (order q : ℝ) := by
        rcases Nat.eq_zero_or_pos (order q) with h | h
        · exact absurd (by exact_mod_cast h) this
        · exact_mod_cast h
      exact hp
    · rw [abs_neg, abs_one, abs_of_pos]
      have := cast_ne_zero_of_mem q hq
      have hp : (0 : ℝ) < (order q : ℝ) := by
        rcases Nat.eq_zero_or_pos (order q) with h | h
        · exact absurd (by exact_mod_cast h) this
        · exact_mod_cast h
      exact hp
  constructor
  · rw [hmag]
    exact RET.Neuro.ReturnLegConfinement.principal_width_eq_inv_order q hq h1
  · unfold reR
    rfl

/-! ## §7 — capstone -/

/-- **REAL (assembled) — the step is a signed torsion label, and the `arccos` width is its shadow.**
(i) The magnitude is pure counting: `|step12| · order = 12`, one `order`-th of a return, with no
angle and no `π`.
(ii) The sign is which of the two generators, and the inverse reverses it — on the circle, where the
law is true, and not over `ℚ`, where it fails at exactly the two self-inverse elements.
(iii) A step is its own negative exactly at the centre, so the directionless elements are produced by
the quotient rather than assigned.
(iv) The step is torsion of exactly its own order, and the `22` non-central elements split `11 + 11`,
one of each inverse pair per side.
(v) The `½` bound is "the least non-trivial order is `2`", not `arccos ≤ π`; and `6` is its own
negative, so half a return is where direction ceases.
(vi) The real part is the cosine of the *signed* step and the cosine identifies a modulation with its
inverse — so the shipped `width` recovers the magnitude and provably nothing else. -/
theorem signed_step_from_order :
    (∀ q ∈ units, (step12 q).natAbs * order q = 12) ∧
    (∀ q ∈ units, stepClass (conj q) = - stepClass q) ∧
    (∀ q ∈ units, (stepClass q = - stepClass q ↔ (q = one ∨ q = negOne))) ∧
    (∀ q ∈ units, (order q) • stepClass q = 0) ∧
    (∀ q ∈ units, imZero q = false → (step12 q < 0 ↔ ¬ (step12 (conj q) < 0))) ∧
    (∀ q ∈ units, order q ≠ 1 → (step12 q).natAbs ≤ 6) ∧
    (((6 : ℤ) : ZMod 12) = - ((6 : ℤ) : ZMod 12)) ∧
    (∀ q ∈ units, Real.cos (2 * π * stepReal q) = reR q) :=
  ⟨step12_magnitude, step_conj, step_self_negative_iff_central, step_torsion,
   sign_splits_each_pair, magnitude_le_half, half_is_directionless,
   fun q hq => real_part_is_cos_of_step q hq⟩

/-! ## Axiom footprint -/

#print axioms stepSign_conj_axial
#print axioms conj_central
#print axioms order_dvd_twelve
#print axioms step12_magnitude
#print axioms step12_values
#print axioms step_conj
#print axioms step_self_negative_iff_central
#print axioms step_torsion
#print axioms step_order_is_exact
#print axioms sign_splits_each_pair
#print axioms split_counts
#print axioms magnitude_le_half
#print axioms half_is_directionless
#print axioms stepReal_eq
#print axioms real_part_is_cos_of_step
#print axioms cos_cannot_see_the_sign
#print axioms width_is_the_magnitude_only
#print axioms signed_step_from_order

end RET.Neuro.SignedStepFromOrder
