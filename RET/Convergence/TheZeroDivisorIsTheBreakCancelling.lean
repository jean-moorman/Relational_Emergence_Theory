/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheZeroDivisorIsTheBreakCancelling — the octonions have no zero divisors, for all elements; in
  their doubling, the product of `⟨a, b⟩` and `⟨a·r, b·r⟩` for imaginary `a, b, r` has imaginary part
  `2·((b·r)·a) − associator b r a`; so an associating triple gives no zero divisor, and the depth-3
  break cancels it

## Depth 3 keeps the division property

The octonion norm `normOO` — the sum of the squares of the eight integer components — is
multiplicative (`normOO_mul`, a polynomial identity), and it vanishes only at `0`
(`normOO_eq_zero`). So the octonions have no zero divisors (`octonions_have_no_zero_divisors`).

## The law at depth 4

Conjugation reverses octonion products (`conj_mul_OO`). With that and the floor
(`TheGluingFloorHoldsForEveryPair.left_alternative`, `right_alternative`), for imaginary `a, b, r`
(`conj a = −a`, and likewise) the sedenion product is

  > `⟨a, b⟩ · ⟨a·r, b·r⟩ = ⟨(a·a)·r − r·(b·b), 2·((b·r)·a) − associator b r a⟩`

(`family_product`). Hence:

* **an associating triple gives no zero divisor** (`an_associating_triple_gives_no_zero_divisor`):
  if `associator b r a = 0` and `a, b, r ≠ 0`, the imaginary part is `2·((b·r)·a)`, which is nonzero
  because the octonions have no zero divisors and `ℤ` has no `2`-torsion;
* **a zero divisor of this form is a nonzero associator**
  (`a_zero_divisor_of_this_form_is_a_nonzero_associator`): if the product vanishes, then
  `associator b r a = 2·((b·r)·a) ≠ 0`.

## At the break

At `a = e₁`, `b = e₂`, `r = eL` the associator `associator e₂ eL e₁` equals `2·((e₂·eL)·e₁)` and
`e₁·e₁ = e₂·e₂`, so both parts vanish (`the_break_cancels`), and `⟨e₁, e₂⟩ · ⟨e₁·eL, e₂·eL⟩ = 0` with
both factors nonzero (`the_break_gives_a_zero_divisor`). The sedenions therefore have a zero divisor,
and it is the depth-3 associator cancelling.

No domain term occurs in any statement.
-/

import RET.Convergence.TheBreakIsWhatTheNextDoublingLoses

set_option linter.unusedVariables false

namespace RET.Convergence.TheZeroDivisorIsTheBreakCancelling

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO e1 e2 eL re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero
   associator_e1_e2_eL_ne_zero)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  renaming associator → octAssociator
open RET.Convergence.TheGluingFloorHoldsForEveryPair
  (cd_re_sub cd_im_sub cd_conj_re cd_conj_im int_conj left_alternative right_alternative)
open RET.Convergence.TheBreakIsWhatTheNextDoublingLoses (SS)

/-! ## §1 — depth 3 keeps the division property -/

/-- The **octonion norm**: the sum of the squares of the eight integer components. -/
def normOO (x : OO) : ℤ :=
  x.re.re.re ^ 2 + x.re.re.im ^ 2 + x.re.im.re ^ 2 + x.re.im.im ^ 2 +
  x.im.re.re ^ 2 + x.im.re.im ^ 2 + x.im.im.re ^ 2 + x.im.im.im ^ 2

set_option maxHeartbeats 16000000 in
/-- **F — the octonion norm is multiplicative**, for all elements: a polynomial identity. -/
theorem normOO_mul (x y : OO) : normOO (x * y) = normOO x * normOO y := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := y
  simp only [normOO, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj]
  ring

/-- **F — the norm vanishes only at `0`.** -/
theorem normOO_eq_zero (x : OO) (h : normOO x = 0) : x = 0 := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  simp only [normOO] at h
  have hs := fun (t : ℤ) => sq_nonneg t
  have h0 : a0 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h1 : a1 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h2 : a2 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h3 : a3 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h4 : a4 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h5 : a5 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h6 : a6 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  have h7 : a7 = 0 := by nlinarith [hs a0, hs a1, hs a2, hs a3, hs a4, hs a5, hs a6, hs a7]
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

/-- **F — THE OCTONIONS HAVE NO ZERO DIVISORS.** -/
theorem octonions_have_no_zero_divisors (x y : OO) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : normOO x * normOO y = 0 := by
    rw [← normOO_mul, h]; rfl
  rcases mul_eq_zero.mp hn with hx | hy
  · exact Or.inl (normOO_eq_zero x hx)
  · exact Or.inr (normOO_eq_zero y hy)

/-- **F — `ℤ` has no `2`-torsion in the octonions.** -/
theorem eq_zero_of_add_self (x : OO) (h : x + x = 0) : x = 0 := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  have e := fun (f : OO → ℤ) => congrArg f h
  have k0 := e (fun z => z.re.re.re); have k1 := e (fun z => z.re.re.im)
  have k2 := e (fun z => z.re.im.re); have k3 := e (fun z => z.re.im.im)
  have k4 := e (fun z => z.im.re.re); have k5 := e (fun z => z.im.re.im)
  have k6 := e (fun z => z.im.im.re); have k7 := e (fun z => z.im.im.im)
  simp only [re_add, im_add, re_zero, im_zero] at k0 k1 k2 k3 k4 k5 k6 k7
  have : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
    omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  rfl

/-! ## §2 — the law at depth 4 -/

set_option maxHeartbeats 4000000 in
/-- **F — conjugation reverses octonion products**, for all elements. -/
theorem conj_mul_OO (x y : OO) : conj (x * y) = conj y * conj x := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := y
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj] <;> ring

/-- An octonion is **imaginary** when conjugation negates it. -/
def Imaginary (x : OO) : Prop := conj x = -x

/-- **F — THE LAW.** For imaginary `a, b, r`, the sedenion product of `⟨a, b⟩` and `⟨a·r, b·r⟩` has
real part `(a·a)·r − r·(b·b)` and imaginary part `2·((b·r)·a) − associator b r a`. -/
theorem family_product (a b r : OO) (ha : Imaginary a) (hb : Imaginary b) (hr : Imaginary r) :
    (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩
      = ⟨(a * a) * r - r * (b * b), ((b * r) * a + (b * r) * a) - octAssociator b r a⟩ := by
  unfold Imaginary at ha hb hr
  refine CD.ext ?_ ?_
  · show a * (a * r) - conj (b * r) * b = _
    rw [conj_mul_OO, hr, hb, neg_mul_neg, left_alternative, right_alternative]
  · show (b * r) * a + b * conj (a * r) = _
    rw [conj_mul_OO, hr, ha, neg_mul_neg]
    unfold octAssociator
    abel_nf

/-- **F — an associating triple gives no zero divisor of this form.** If `associator b r a = 0` and
`a, b, r ≠ 0`, the imaginary part of the product is `2·((b·r)·a)`, which is nonzero. -/
theorem an_associating_triple_gives_no_zero_divisor (a b r : OO)
    (ha : Imaginary a) (hb : Imaginary b) (hr : Imaginary r)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hr0 : r ≠ 0) (hassoc : octAssociator b r a = 0) :
    (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩ ≠ 0 := by
  intro h
  rw [family_product a b r ha hb hr] at h
  have him := congrArg CD.im h
  simp only [im_zero, hassoc, sub_zero] at him
  have hbra : (b * r) * a = 0 := eq_zero_of_add_self _ him
  rcases octonions_have_no_zero_divisors _ _ hbra with hbr | h0
  · rcases octonions_have_no_zero_divisors _ _ hbr with h1 | h1
    · exact hb0 h1
    · exact hr0 h1
  · exact ha0 h0

/-- **F — a zero divisor of this form is a nonzero associator.** If the product vanishes, the
associator `associator b r a` equals `2·((b·r)·a)`, and for nonzero `a, b, r` it is nonzero. -/
theorem a_zero_divisor_of_this_form_is_a_nonzero_associator (a b r : OO)
    (ha : Imaginary a) (hb : Imaginary b) (hr : Imaginary r)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hr0 : r ≠ 0)
    (h : (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩ = 0) :
    octAssociator b r a = (b * r) * a + (b * r) * a ∧ octAssociator b r a ≠ 0 := by
  refine ⟨?_, fun hz => an_associating_triple_gives_no_zero_divisor a b r ha hb hr ha0 hb0 hr0 hz h⟩
  rw [family_product a b r ha hb hr] at h
  have him := congrArg CD.im h
  simp only [im_zero] at him
  exact (sub_eq_zero.mp him).symm

/-! ## §3 — at the break -/

/-- **F — the break's triple is imaginary.** -/
theorem the_break_triple_is_imaginary : Imaginary e1 ∧ Imaginary e2 ∧ Imaginary eL := by
  unfold Imaginary; decide

/-- **F — THE BREAK CANCELS.** At `e₁, e₂, eL` the associator `associator e₂ eL e₁` is exactly
`2·((e₂·eL)·e₁)`, and `e₁·e₁ = e₂·e₂`. -/
theorem the_break_cancels :
    octAssociator e2 eL e1 = (e2 * eL) * e1 + (e2 * eL) * e1 ∧ e1 * e1 = e2 * e2 := by
  constructor <;> decide

/-- **F — the break's associator here is the shipped nonzero one, cyclically.** -/
theorem the_cancelling_associator_is_the_break :
    octAssociator e2 eL e1 = octAssociator e1 e2 eL ∧ octAssociator e2 eL e1 ≠ 0 := by
  constructor <;> decide

/-- **F — THE BREAK GIVES A ZERO DIVISOR.** `⟨e₁, e₂⟩ · ⟨e₁·eL, e₂·eL⟩ = 0`, with both factors nonzero:
both parts of `family_product` vanish because the depth-3 associator cancels `2·((e₂·eL)·e₁)`. -/
theorem the_break_gives_a_zero_divisor :
    (⟨e1, e2⟩ : SS) ≠ 0 ∧ (⟨e1 * eL, e2 * eL⟩ : SS) ≠ 0 ∧
    (⟨e1, e2⟩ : SS) * ⟨e1 * eL, e2 * eL⟩ = 0 := by
  obtain ⟨ha, hb, hr⟩ := the_break_triple_is_imaginary
  obtain ⟨hc, hsq⟩ := the_break_cancels
  refine ⟨by decide, by decide, ?_⟩
  rw [family_product e1 e2 eL ha hb hr, hc, sub_self, hsq]
  refine CD.ext ?_ ?_
  · show (e2 * e2) * eL - eL * (e2 * e2) = 0
    decide
  · rfl

/-- **F — so the sedenions are not a division algebra, because of the break.** -/
theorem the_sedenions_lose_division :
    ∃ x y : SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨_, _, the_break_gives_a_zero_divisor.1, the_break_gives_a_zero_divisor.2.1,
   the_break_gives_a_zero_divisor.2.2⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the zero divisor is the break cancelling.**

(i) The octonion norm is multiplicative, so the octonions have no zero divisors.
(ii) For imaginary `a, b, r`, `⟨a, b⟩ · ⟨a·r, b·r⟩ = ⟨(a·a)·r − r·(b·b), 2·((b·r)·a) − associator b r a⟩`.
(iii) An associating nonzero imaginary triple gives no zero divisor of this form, and a zero divisor
of this form has associator `2·((b·r)·a) ≠ 0`.
(iv) At `e₁, e₂, eL` the associator equals `2·((e₂·eL)·e₁)` and is the shipped nonzero associator
cyclically; so `⟨e₁, e₂⟩ · ⟨e₁·eL, e₂·eL⟩ = 0` with both factors nonzero. -/
theorem the_zero_divisor_is_the_break_cancelling :
    (∀ x y : OO, normOO (x * y) = normOO x * normOO y) ∧
    (∀ x y : OO, x * y = 0 → x = 0 ∨ y = 0) ∧
    (∀ a b r : OO, Imaginary a → Imaginary b → Imaginary r →
      (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩
        = ⟨(a * a) * r - r * (b * b), ((b * r) * a + (b * r) * a) - octAssociator b r a⟩) ∧
    (∀ a b r : OO, Imaginary a → Imaginary b → Imaginary r → a ≠ 0 → b ≠ 0 → r ≠ 0 →
      octAssociator b r a = 0 → (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩ ≠ 0) ∧
    (∀ a b r : OO, Imaginary a → Imaginary b → Imaginary r → a ≠ 0 → b ≠ 0 → r ≠ 0 →
      (⟨a, b⟩ : SS) * ⟨a * r, b * r⟩ = 0 →
        octAssociator b r a = (b * r) * a + (b * r) * a ∧ octAssociator b r a ≠ 0) ∧
    (octAssociator e2 eL e1 = octAssociator e1 e2 eL ∧ octAssociator e2 eL e1 ≠ 0) ∧
    ((⟨e1, e2⟩ : SS) ≠ 0 ∧ (⟨e1 * eL, e2 * eL⟩ : SS) ≠ 0 ∧
      (⟨e1, e2⟩ : SS) * ⟨e1 * eL, e2 * eL⟩ = 0) :=
  ⟨normOO_mul, octonions_have_no_zero_divisors, family_product,
   an_associating_triple_gives_no_zero_divisor,
   a_zero_divisor_of_this_form_is_a_nonzero_associator,
   the_cancelling_associator_is_the_break, the_break_gives_a_zero_divisor⟩

/-! ## Axiom footprint -/

#print axioms normOO_mul
#print axioms normOO_eq_zero
#print axioms octonions_have_no_zero_divisors
#print axioms eq_zero_of_add_self
#print axioms conj_mul_OO
#print axioms family_product
#print axioms an_associating_triple_gives_no_zero_divisor
#print axioms a_zero_divisor_of_this_form_is_a_nonzero_associator
#print axioms the_break_cancels
#print axioms the_cancelling_associator_is_the_break
#print axioms the_break_gives_a_zero_divisor
#print axioms the_sedenions_lose_division
#print axioms the_zero_divisor_is_the_break_cancelling

end RET.Convergence.TheZeroDivisorIsTheBreakCancelling
