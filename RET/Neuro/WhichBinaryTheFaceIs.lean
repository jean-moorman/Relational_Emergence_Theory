/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WhichBinaryTheFaceIs — of the eight type-level mirror-flipping binaries, the face is the
  one that is zero on the narrower member of each mirror pair; equivalently it is the SIGN OF THE
  DISPLACEMENT of the gate width from the mediator's width, and that displacement is what the mirror
  negates

A type-level `ZMod 2` that the mirror flips has one free bit per mirror-orbit off the mediator, and
there are three such orbits — the axis-free pair and the two body-diagonal class pairs. So eight such
binaries exist and the exchange alone does not pick one. This module picks it, from a quantity that
is already shipped.

**The width carries the mirror's action, and it is not a bit.**
`MirrorSectorsOfModulation.width_mirror` gives `width (−r) = ½ − width r` — the mirror acts on gate
widths as a **reflection about the quarter**, with `width_mirror_fixed_iff_quarter` making `¼` its
unique fixed point and `re_zero_iff_width_quarter` identifying that fixed point with the vanishing of
the real part *by a route that never mentions conjugacy*.

Widths are counted here in **twelfths**, which is the group's own exponent and the denominator
`SignedStepFromOrder` already uses: the five admissible widths are `0, 2, 3, 4, 6` and the quarter is
`3`. Everything structural is then decided over the integers rather than estimated.

**So the displacement from the quarter is negated, and vanishes exactly at the mediator.**
`the_displacement_is_negated`, `the_displacement_vanishes_iff_mediator`. A quantity negated by the
exchange has a sign, and a sign has no free bits: it is one function, not one bit per orbit.

  > **The face is the sign of `3 − width`** (`the_face_is_the_sign_of_the_displacement`), which is
  > the same function as the sign of the real part — the two routes agree on all twenty-four.

**And that is the uniqueness.** Since the reflection is about the quarter, each mirror pair off the
mediator has a strictly narrower and a strictly wider member (`widths_differ_off_the_mediator`), and

  > `the_narrower_criterion_determines_the_face` — **any** type-level binary that the mirror flips
  > and that is zero on the narrower member equals the face off the mediator.

One condition, eight candidates, one survivor. The condition is not a labelling: `wider` is the
dynamical order, since `ChannelOrientationDoublets.wider_gate_fires_from_further_back` makes a wider
gate fire a target from further back, and the two widths of a pair partition the return leg exactly
(`widths_complementary`).

**The tempting route is refuted rather than left aside.** One wants to ask for a *homomorphism*, and
that kills all eight: the centre is a square (`the_centre_is_a_square`), so multiplicativity forces
its value to zero (`multiplicativity_forces_the_centre_to_zero`), and then the mirror cannot flip
anything at all (`multiplicativity_kills_the_flip`). The face is accordingly not multiplicative
(`the_face_is_not_multiplicative`). Asking for a character selects none of the eight, not one of
them.

## What is proved (0-sorry, no `native_decide`)

The twelfth-valued width and its five values; the mirror's reflection of it about the quarter and the
negation of the displacement; the displacement vanishing exactly at the mediator; the face as the
displacement's sign; that widths differ strictly off the mediator and coincide on it; the narrower
criterion and its determination of the face among all candidates; that the face satisfies it; the
multiplicativity refutation in three steps; and the shipped real-valued statements re-exported at the
point of use. Six variants are refuted in §7.

No domain term occurs in any statement.
-/

import RET.Neuro.TheFaceIsTheSignOffItsZero
import RET.Neuro.MirrorSectorsOfModulation
import RET.Neuro.ChannelOrientationDoublets
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WhichBinaryTheFaceIs

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne mul conj)
open RET.Neuro.TwoTGateWidths (order reR)
open RET.Neuro.ReturnLegConfinement (width)
open RET.Neuro.MirrorBlindIdentification (mirror_mem)
open RET.Neuro.TheFaceIsTheSignOffItsZero
  (sign face IsTypeLevel the_mirror_flips_the_sign zero_set_iff_order_four)

/-! ## §1 — the width in twelfths, and the mirror's reflection of it -/

/-- The gate width **in twelfths** — the group's own exponent, and the denominator over which
`SignedStepFromOrder` reads a step. The identity's principal width is `0`; otherwise it is
`1/order`, which in twelfths is `12/order`. -/
def w12 (q : HQ) : ℤ := if order q = 1 then 0 else ((12 / order q : ℕ) : ℤ)

/-- **F — it takes exactly the five admissible values**, and the quarter is `3`. -/
theorem w12_values :
    ∀ q ∈ units, w12 q = 0 ∨ w12 q = 2 ∨ w12 q = 3 ∨ w12 q = 4 ∨ w12 q = 6 := by decide

/-- **F (re-exported) — and off the identity it is the shipped real width.** -/
theorem w12_is_the_shipped_width (q : HQ) (hq : q ∈ units) (h1 : order q ≠ 1) :
    width (reR q) = 1 / (order q : ℝ) :=
  RET.Neuro.ReturnLegConfinement.principal_width_eq_inv_order q hq h1

/-- **F (re-exported) — THE MIRROR REFLECTS THE WIDTH ABOUT THE QUARTER**, for every real. -/
theorem the_shipped_reflection (r : ℝ) : width (-r) = 1 / 2 - width r :=
  RET.Neuro.MirrorSectorsOfModulation.width_mirror r

/-- **F (re-exported) — whose unique fixed point is the quarter.** -/
theorem the_shipped_fixed_point (r : ℝ) : width (-r) = width r ↔ width r = 1 / 4 :=
  RET.Neuro.MirrorSectorsOfModulation.width_mirror_fixed_iff_quarter r

/-- **F (re-exported) — and the quarter is exactly where the real part vanishes**, by a route that
never mentions conjugacy. This is what ties the width story to the sign story. -/
theorem the_quarter_is_the_vanishing_real_part (r : ℝ) : r = 0 ↔ width r = 1 / 4 :=
  RET.Neuro.MirrorSectorsOfModulation.re_zero_iff_width_quarter r

/-- **F — the same reflection in twelfths, decided over the repertoire.** `½` is `6`. -/
theorem the_mirror_reflects_the_width :
    ∀ q ∈ units, w12 (mul negOne q) = 6 - w12 q := by decide

/-! ## §2 — the displacement from the quarter: negated, and vanishing at the mediator -/

/-- The **displacement** of a modulation's width from the mediator's, in twelfths. -/
def disp (q : HQ) : ℤ := 3 - w12 q

/-- **F — the mirror NEGATES the displacement.** A reflection about the quarter sends `3 − w` to
`−(3 − w)`. So the exchange acts on this quantity as a sign change, and a sign change has a sign —
one function, not one bit per orbit. -/
theorem the_displacement_is_negated : ∀ q ∈ units, disp (mul negOne q) = - disp q := by decide

/-- **F — and it vanishes exactly at the mediator.** -/
theorem the_displacement_vanishes_iff_mediator :
    ∀ q ∈ units, (disp q = 0 ↔ order q = 4) := by decide

/-- **F — so off the mediator the two members of a mirror pair have strictly different widths.**
This is what gives each pair a narrower and a wider member, and it is exactly what fails at the
mediator. -/
theorem widths_differ_off_the_mediator :
    ∀ q ∈ units, sign q ≠ 0 → w12 q ≠ w12 (mul negOne q) := by decide

/-- **F — while at the mediator they coincide.** The fixed point of the reflection, elementwise. -/
theorem widths_coincide_at_the_mediator :
    ∀ q ∈ units, sign q = 0 → w12 q = w12 (mul negOne q) := by decide

/-! ## §3 — the face IS the sign of the displacement -/

/-- **F — THE IDENTIFICATION.** The face is `0` exactly where the displacement is positive — that
is, exactly where the width is below the mediator's. With `the_displacement_is_negated` this says the
face is the displacement's sign, and with `the_quarter_is_the_vanishing_real_part` it says the width
route and the real-part route are one function. -/
theorem the_face_is_the_sign_of_the_displacement :
    ∀ q ∈ units, (face q = 0 ↔ 0 < disp q) ∧ (face q = 1 ↔ disp q ≤ 0) := by decide

/-- **F — stated on the width directly.** -/
theorem the_face_is_the_width_comparison :
    ∀ q ∈ units, (face q = 0 ↔ w12 q < 3) ∧ (face q = 1 ↔ 3 ≤ w12 q) := by decide

/-! ## §4 — THE UNIQUENESS: the narrower criterion picks one of the eight -/

/-- A binary is **zero on the narrower** when it vanishes on whichever member of a mirror pair has
the smaller gate width. -/
def ZeroOnTheNarrower (f : HQ → ZMod 2) : Prop :=
  ∀ q ∈ units, w12 q < w12 (mul negOne q) → f q = 0

/-- **F — the face satisfies it.** -/
theorem face_is_zero_on_the_narrower : ZeroOnTheNarrower face := by
  unfold ZeroOnTheNarrower; decide

/-- **F (re-exported) — and the face flips off the mediator.** -/
theorem face_flips : ∀ q ∈ units, sign q ≠ 0 → face (mul negOne q) = face q + 1 :=
  RET.Neuro.TheFaceIsTheSignOffItsZero.face_flips_off_the_zero_set

/-- **F — every element off the mediator is the narrower or the wider member.** -/
theorem narrower_or_wider :
    ∀ q ∈ units, sign q ≠ 0 →
      w12 q < w12 (mul negOne q) ∨ w12 (mul negOne q) < w12 q := by decide

/-- **F — the mirror partner of an element off the mediator is also off it.** -/
theorem the_partner_is_also_off_the_mediator :
    ∀ q ∈ units, sign q ≠ 0 → sign (mul negOne q) ≠ 0 := by decide

/-- **F (re-exported) — and the mirror is an involution on the repertoire.** -/
theorem mirror_involutive_here : ∀ q ∈ units, mul negOne (mul negOne q) = q :=
  RET.Neuro.DiagonalKindsAreMirrorFaces.mirror_is_an_involution

/-- **F — in a two-element group, `a + 1 = 0` forces `a = 1`.** -/
theorem eq_one_of_succ_eq_zero : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide

/-- **F — THE DETERMINATION. Any candidate satisfying the criterion IS the face, off the mediator.**
Eight type-level binaries flip under the mirror; exactly one is zero on the narrower member of each
pair; and that one agrees with the face wherever the face has a value. The three free bits are spent
by a single condition, because the width strictly orders each pair. -/
theorem the_narrower_criterion_determines_the_face
    (f : HQ → ZMod 2)
    (hflip : ∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1)
    (hn : ZeroOnTheNarrower f) :
    ∀ q ∈ units, sign q ≠ 0 → f q = face q := by
  intro q hq hs
  rcases narrower_or_wider q hq hs with hlt | hgt
  · rw [hn q hq hlt, face_is_zero_on_the_narrower q hq hlt]
  · have hmq : mul negOne q ∈ units := mirror_mem q hq
    have hback : mul negOne (mul negOne q) = q := mirror_involutive_here q hq
    have hnar : w12 (mul negOne q) < w12 (mul negOne (mul negOne q)) := by
      rw [hback]; exact hgt
    have hf0 : f (mul negOne q) = 0 := hn (mul negOne q) hmq hnar
    have hface0 : face (mul negOne q) = 0 :=
      face_is_zero_on_the_narrower (mul negOne q) hmq hnar
    have hz : f q + 1 = 0 := by rw [← hflip q hq hs]; exact hf0
    have hzf : face q + 1 = 0 := by rw [← face_flips q hq hs]; exact hface0
    rw [eq_one_of_succ_eq_zero (f q) hz, eq_one_of_succ_eq_zero (face q) hzf]

/-! ## §5 — the criterion is dynamical, not a labelling -/

/-- **F (re-exported) — a wider gate fires a target from further back.** So the width order is the
permissiveness order: "narrower" names a derived dynamical property and not a chosen side. -/
theorem wider_fires_from_further_back {w₁ w₂ D : ℝ} (hle : w₁ ≤ w₂) (h : 1 ≤ D + w₁) :
    1 ≤ D + w₂ :=
  RET.Neuro.ChannelOrientationDoublets.wider_gate_fires_from_further_back hle h

/-- **F (re-exported) — and the two members of a mirror pair have complementary widths**, summing to
exactly the length of the return leg. So each pair partitions that leg into a narrower and a wider
part with no gap and no overlap. -/
theorem the_pair_partitions_the_leg (r : ℝ) : width r + width (-r) = 1 / 2 :=
  RET.Neuro.ChannelOrientationDoublets.widths_complementary r

/-! ## §6 — the tempting route, REFUTED: multiplicativity selects none of the eight -/

/-- **F — in a two-element group every element is its own negative.** -/
theorem two_is_zero : ∀ a : ZMod 2, a + a = 0 := by decide

/-- **F — the centre is a square.** -/
theorem the_centre_is_a_square : ∃ x ∈ units, mul x x = negOne := by decide

/-- **F — so multiplicativity forces the centre's value to zero.** -/
theorem multiplicativity_forces_the_centre_to_zero
    (f : HQ → ZMod 2) (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y) :
    f negOne = 0 := by
  obtain ⟨x, hx, hxx⟩ := the_centre_is_a_square
  have h := hf x hx x hx
  rw [hxx] at h
  rw [h]
  exact two_is_zero (f x)

/-- **F — and then the mirror flips nothing at all.** A multiplicative candidate is constant on every
mirror pair, so it is none of the eight: asking for a character selects none of them rather than
selecting one. -/
theorem multiplicativity_kills_the_flip
    (f : HQ → ZMod 2) (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y) :
    ∀ q ∈ units, f (mul negOne q) = f q := by
  intro q hq
  have hneg : negOne ∈ units := by decide
  rw [hf negOne hneg q hq, multiplicativity_forces_the_centre_to_zero f hf, zero_add]

/-- **F — and the face is accordingly not multiplicative**, exhibited. -/
theorem the_face_is_not_multiplicative :
    ¬ (∀ x ∈ units, ∀ y ∈ units, face (mul x y) = face x + face y) := by decide

/-! ## §7 — the false variants, REFUTED -/

/-- **F — the displacement is not identically zero.** -/
theorem refutes_trivial_displacement : ∃ q ∈ units, disp q ≠ 0 := by decide

/-- **F — nor nowhere zero.** So §2's vanishing locus is a genuine proper subset. -/
theorem refutes_nonvanishing_displacement : ∃ q ∈ units, disp q = 0 := by decide

/-- **F — the widths do NOT differ everywhere**, so `widths_differ_off_the_mediator`'s hypothesis is
load-bearing and the criterion genuinely fails to apply at the mediator. -/
theorem refutes_widths_differ_everywhere :
    ¬ (∀ q ∈ units, w12 q ≠ w12 (mul negOne q)) := by decide

/-- **F — the face is not zero on the WIDER member**, so the criterion picks a side rather than being
satisfied by both. -/
theorem refutes_zero_on_the_wider :
    ¬ (∀ q ∈ units, w12 (mul negOne q) < w12 q → face q = 0) := by decide

/-- **F — the opposite binary is also type-level and also flips**, so the exchange alone really does
not pick a side and the narrower criterion is what does the work. -/
theorem refutes_the_flip_alone_determines :
    IsTypeLevel (fun q => face q + 1) ∧
    (∀ q ∈ units, sign q ≠ 0 →
      (fun q => face q + 1) (mul negOne q) = (fun q => face q + 1) q + 1) := by
  constructor
  · intro q hq h hh
    show face (RET.Neuro.MirrorClassInvolution.conjBy h q) + 1 = face q + 1
    rw [RET.Neuro.TheFaceIsTheSignOffItsZero.face_is_type_level q hq h hh]
  · intro q hq hs
    show face (mul negOne q) + 1 = face q + 1 + 1
    rw [face_flips q hq hs]

/-- **F — and the width comparison is not one-sided**: both sides of the quarter are occupied. -/
theorem refutes_one_sided_widths :
    (∃ q ∈ units, w12 q < 3) ∧ (∃ q ∈ units, 3 < w12 q) := by
  constructor <;> decide

/-! ## §8 — capstone -/

/-- **F (capstone) — which of the eight the face is.**

(i) The mirror acts on gate widths as the reflection `w ↦ ½ − w`, whose unique fixed point is the
quarter, and the quarter is exactly where the real part vanishes — by a route that never mentions
conjugacy.
(ii) So the displacement from the quarter is **negated** by the exchange and vanishes exactly at the
mediator. A negated quantity has a sign, and a sign has no free bits.
(iii) The face is that sign: `face q = 0` exactly where the width is below the quarter.
(iv) Off the mediator the two members of a pair have strictly different widths, so each pair has a
narrower and a wider member — and **any** type-level binary that the mirror flips and that is zero on
the narrower member equals the face there. One condition spends all three free bits.
(v) The criterion is dynamical: a wider gate fires from further back, and the two widths of a pair
partition the return leg exactly.
(vi) The tempting alternative fails: the centre is a square, so a multiplicative candidate must send
it to zero, and then the mirror flips nothing — a character selects none of the eight. -/
theorem which_binary_the_face_is :
    (∀ r : ℝ, width (-r) = 1 / 2 - width r) ∧
    (∀ r : ℝ, r = 0 ↔ width r = 1 / 4) ∧
    (∀ q ∈ units, disp (mul negOne q) = - disp q) ∧
    (∀ q ∈ units, (disp q = 0 ↔ order q = 4)) ∧
    (∀ q ∈ units, (face q = 0 ↔ 0 < disp q)) ∧
    (∀ q ∈ units, sign q ≠ 0 → w12 q ≠ w12 (mul negOne q)) ∧
    ZeroOnTheNarrower face ∧
    (∀ f : HQ → ZMod 2,
      (∀ q ∈ units, sign q ≠ 0 → f (mul negOne q) = f q + 1) →
      ZeroOnTheNarrower f →
      ∀ q ∈ units, sign q ≠ 0 → f q = face q) ∧
    (∀ f : HQ → ZMod 2, (∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y) →
      ∀ q ∈ units, f (mul negOne q) = f q) :=
  ⟨the_shipped_reflection, the_quarter_is_the_vanishing_real_part,
   the_displacement_is_negated, the_displacement_vanishes_iff_mediator,
   fun q hq => (the_face_is_the_sign_of_the_displacement q hq).1,
   widths_differ_off_the_mediator, face_is_zero_on_the_narrower,
   fun f hflip hn => the_narrower_criterion_determines_the_face f hflip hn,
   multiplicativity_kills_the_flip⟩

/-! ## Axiom footprint -/

#print axioms w12_values
#print axioms w12_is_the_shipped_width
#print axioms the_shipped_reflection
#print axioms the_shipped_fixed_point
#print axioms the_quarter_is_the_vanishing_real_part
#print axioms the_mirror_reflects_the_width
#print axioms the_displacement_is_negated
#print axioms the_displacement_vanishes_iff_mediator
#print axioms widths_differ_off_the_mediator
#print axioms widths_coincide_at_the_mediator
#print axioms the_face_is_the_sign_of_the_displacement
#print axioms the_face_is_the_width_comparison
#print axioms face_is_zero_on_the_narrower
#print axioms narrower_or_wider
#print axioms the_partner_is_also_off_the_mediator
#print axioms eq_one_of_succ_eq_zero
#print axioms the_narrower_criterion_determines_the_face
#print axioms wider_fires_from_further_back
#print axioms the_pair_partitions_the_leg
#print axioms two_is_zero
#print axioms the_centre_is_a_square
#print axioms multiplicativity_forces_the_centre_to_zero
#print axioms multiplicativity_kills_the_flip
#print axioms the_face_is_not_multiplicative
#print axioms refutes_widths_differ_everywhere
#print axioms refutes_zero_on_the_wider
#print axioms refutes_the_flip_alone_determines
#print axioms refutes_one_sided_widths
#print axioms which_binary_the_face_is

end RET.Neuro.WhichBinaryTheFaceIs
