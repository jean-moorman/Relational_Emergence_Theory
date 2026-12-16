/-
Copyright (c) 2026 RET program. GPL-3.0.

# ThePositionsAreTheAnticommutingUnits — the trinary's three positions are the three depth-2 units;
  they pairwise anticommute, and for pure depth-2 elements anticommuting is exactly vanishing of the
  product's symmetric part, which is perpendicularity; the end-exchange of the twelve-point body is a
  product-reversing map fixing one position and exchanging the other two

## §1 — the three positions, at depth 2

The trinary's position profiles are exactly the three non-null depth-2 addresses
(`TrinaryIsTheDepthTwoBitAddress.profiles_are_exactly_the_nonnull_addresses`), and their units are `iH`,
`jH` and `kH := iH * jH` (`the_positions_are_the_units`). Each squares to `−1`
(`each_position_squares_to_minus_one`), so each has inverse its negative (`each_position_inverts_by_negation`).
They pairwise anticommute (`the_positions_anticommute`) and no two commute
(`no_two_positions_commute`).

`halfTurn u x := −(u·x·u)`, which is `u·x·(−u)` (`halfTurn_is_conjugation`). The half-turn about each position
fixes that position and negates the other two (`halfTurn_fixes_its_own_and_negates_the_others`), and left
multiplication by each position carries one of the other two onto the other, up to sign
(`each_position_carries_the_other_two`).

## §2 — the product's symmetric part, over any commutative ring with trivial conjugation

`pureQ a b c` is the pure depth-2 element with coordinates `a, b, c` along `iH, jH, kH`
(`the_units_are_pure`). For two pure elements the symmetric product is the real scalar
`−2(aa' + bb' + cc')` (`sym_product`), the square of a pure element is `−(a² + b² + c²)`
(`square_is_minus_the_norm`), and two pure elements anticommute exactly when `aa' + bb' + cc' = 0`
(`anticommute_iff_perp`, over a domain of characteristic zero).

Conjugation reverses products (`conj_reverses_products`). `swapJK` exchanges the `jH` and `kH`
coordinates; it also reverses products (`swapJK_reverses_products`) and is an involution
(`swapJK_involutive`).

## §3 — `swapJK` on the units

`swapJK` fixes `iH` and exchanges `jH` and `kH` (`swapJK_on_the_units`). It is not multiplicative:
`swapJK (iH·jH) ≠ swapJK iH · swapJK jH`, while `swapJK (iH·jH) = swapJK jH · swapJK iH`
(`swapJK_reverses_and_does_not_preserve`).

## §4 — the twelve-point body in the depth-2 units

`body t` is the set of pure elements `(0, ±1, ±t)`, `(±t, 0, ±1)`, `(±1, ±t, 0)`. The squared difference of
two pure elements is `−d2` of their coordinates, with `d2` the shipped
`JitterbugHalfSystolePassage.d2` (`square_of_difference_is_minus_d2`). For `t ≠ 0`, `swapJK` carries
`body t` onto `body t⁻¹` scaled by `t` (`swapJK_carries_the_body`). For `t > 0`, `swapJK` carries `body t`
into itself exactly when `t = 1` (`swapJK_preserves_the_body_iff`), which is exactly the shipped
`Equilibrium t` (`swapJK_preserves_the_body_iff_equilibrium`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Convergence.JitterbugHalfSystolePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ThePositionsAreTheAnticommutingUnits

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)
open RET.Neuro.DualScopeIsTheRegisterExchange (trinaryProfiles)

/-! ## §1 — the three positions, at depth 2 -/

/-- The third depth-2 unit: the product of the two single-bit ones. -/
def kH : HH := iH * jH

/-- The depth-2 unit `1`. -/
def oneH : HH := ⟨⟨1, 0⟩, 0⟩

/-- The depth-2 element `−1`. -/
def negOneH : HH := ⟨⟨-1, 0⟩, 0⟩

/-- **F (re-exported) — the trinary's profiles are exactly the non-null depth-2 addresses.** -/
theorem the_profiles_are_the_nonnull_addresses :
    ∀ p : Bool × Bool, p ∈ trinaryProfiles ↔ p ≠ (false, false) :=
  RET.Convergence.TrinaryIsTheDepthTwoBitAddress.profiles_are_exactly_the_nonnull_addresses

/-- **F — the non-null addresses' units are `iH`, `jH`, `kH`.** -/
theorem the_positions_are_the_units :
    addrOf (false, true) = iH ∧ addrOf (true, false) = jH ∧ addrOf (true, true) = kH := by
  decide

/-- **F — each position squares to `−1`.** -/
theorem each_position_squares_to_minus_one :
    iH * iH = negOneH ∧ jH * jH = negOneH ∧ kH * kH = negOneH := by decide

/-- **F — so each position's inverse is its negative.** -/
theorem each_position_inverts_by_negation :
    iH * -iH = oneH ∧ -iH * iH = oneH ∧ jH * -jH = oneH ∧ -jH * jH = oneH ∧
    kH * -kH = oneH ∧ -kH * kH = oneH := by decide

/-- **F — THE POSITIONS PAIRWISE ANTICOMMUTE.** -/
theorem the_positions_anticommute :
    iH * jH = -(jH * iH) ∧ jH * kH = -(kH * jH) ∧ kH * iH = -(iH * kH) := by decide

/-- **F — and no two of them commute.** -/
theorem no_two_positions_commute :
    iH * jH ≠ jH * iH ∧ jH * kH ≠ kH * jH ∧ kH * iH ≠ iH * kH := by decide

/-- The **half-turn about `u`**: `x ↦ −(u·x·u)`. -/
def halfTurn (u x : HH) : HH := -(u * x * u)

/-- **F — the half-turn is conjugation by `u`**, whose inverse is `−u`. -/
theorem halfTurn_is_conjugation (u x : HH) : halfTurn u x = u * x * (-u) := by
  simp [halfTurn, mul_neg]

/-- **F — THE HALF-TURN ABOUT EACH POSITION FIXES THAT POSITION AND NEGATES THE OTHER TWO.** -/
theorem halfTurn_fixes_its_own_and_negates_the_others :
    (halfTurn iH iH = iH ∧ halfTurn iH jH = -jH ∧ halfTurn iH kH = -kH) ∧
    (halfTurn jH jH = jH ∧ halfTurn jH iH = -iH ∧ halfTurn jH kH = -kH) ∧
    (halfTurn kH kH = kH ∧ halfTurn kH iH = -iH ∧ halfTurn kH jH = -jH) := by decide

/-- **F — EACH POSITION CARRIES THE OTHER TWO ONTO EACH OTHER**, up to sign, by left
multiplication. -/
theorem each_position_carries_the_other_two :
    (iH * jH = kH ∧ iH * kH = -jH) ∧ (jH * kH = iH ∧ jH * iH = -kH) ∧
    (kH * iH = jH ∧ kH * jH = -iH) := by decide

/-! ## §2 — the product's symmetric part, over any commutative ring with trivial conjugation -/

section Algebra

variable {R : Type*} [CommRing R] [StarConj R]

/-- The **pure depth-2 element** with coordinates `a, b, c` along `iH, jH, kH`. -/
def pureQ (a b c : R) : CD (CD R) := ⟨⟨0, a⟩, ⟨b, c⟩⟩

theorem conj_CD (x : CD R) : StarConj.conj x = (⟨StarConj.conj x.re, -x.im⟩ : CD R) := rfl

theorem conj_CDCD (x : CD (CD R)) :
    StarConj.conj x = (⟨StarConj.conj x.re, -x.im⟩ : CD (CD R)) := rfl

omit [StarConj R] in
/-- **F — the pure elements' coordinates are recovered from them.** -/
theorem pureQ_inj {a b c a' b' c' : R} (h : pureQ a b c = pureQ a' b' c') :
    a = a' ∧ b = b' ∧ c = c' :=
  ⟨congrArg (fun z : CD (CD R) => z.re.im) h, congrArg (fun z : CD (CD R) => z.im.re) h,
   congrArg (fun z : CD (CD R) => z.im.im) h⟩

omit [StarConj R] in
theorem pureQ_congr {a b c a' b' c' : R} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    pureQ a b c = pureQ a' b' c' := by
  subst h1; subst h2; subst h3; rfl

variable (hR : ∀ x : R, StarConj.conj x = x)
include hR

/-- **F — THE SYMMETRIC PRODUCT OF TWO PURE ELEMENTS IS THE SCALAR `−2(aa' + bb' + cc')`.** -/
theorem sym_product (a b c a' b' c' : R) :
    pureQ a b c * pureQ a' b' c' + pureQ a' b' c' * pureQ a b c
      = (⟨⟨-2 * (a * a' + b * b' + c * c'), 0⟩, 0⟩ : CD (CD R)) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [pureQ, re_add, im_add, re_mul, im_mul, conj_CD, hR, re_zero, im_zero,
      sub_eq_add_neg, re_neg, im_neg] <;> ring

/-- **F — the square of a pure element is `−(a² + b² + c²)`.** -/
theorem square_is_minus_the_norm (a b c : R) :
    pureQ a b c * pureQ a b c = (⟨⟨-(a * a + b * b + c * c), 0⟩, 0⟩ : CD (CD R)) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [pureQ, re_add, im_add, re_mul, im_mul, conj_CD, hR, re_zero, im_zero,
      sub_eq_add_neg, re_neg, im_neg] <;> ring

/-- **F — CONJUGATION REVERSES PRODUCTS.** -/
theorem conj_reverses_products (x y : CD (CD R)) :
    StarConj.conj (x * y) = StarConj.conj y * StarConj.conj x := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, conj_CDCD, conj_CD, hR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

omit hR in
/-- **The `jH`–`kH` exchange**: the `jH` and `kH` coordinates swapped. -/
def swapJK (x : CD (CD R)) : CD (CD R) := ⟨x.re, ⟨x.im.im, x.im.re⟩⟩

omit hR [StarConj R] in
theorem swapJK_pureQ (a b c : R) : swapJK (pureQ a b c) = pureQ a c b := rfl

omit hR [CommRing R] [StarConj R] in
/-- **F — the exchange is an involution.** -/
theorem swapJK_involutive (x : CD (CD R)) : swapJK (swapJK x) = x := rfl

/-- **F — THE EXCHANGE REVERSES PRODUCTS.** -/
theorem swapJK_reverses_products (x y : CD (CD R)) :
    swapJK (x * y) = swapJK y * swapJK x := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [swapJK, re_mul, im_mul, conj_CD, hR, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

omit hR in
/-- **F — TWO PURE ELEMENTS ANTICOMMUTE EXACTLY WHEN `aa' + bb' + cc' = 0`.** -/
theorem anticommute_iff_perp [IsDomain R] [CharZero R]
    (hR : ∀ x : R, StarConj.conj x = x) (a b c a' b' c' : R) :
    pureQ a b c * pureQ a' b' c' = -(pureQ a' b' c' * pureQ a b c) ↔
      a * a' + b * b' + c * c' = 0 := by
  have h := sym_product hR a b c a' b' c'
  constructor
  · intro hac
    rw [hac, neg_add_cancel] at h
    have h0 := congrArg (fun z : CD (CD R) => z.re.re) h
    simp only [re_zero] at h0
    have h2 : (-2 : R) ≠ 0 := by norm_num
    rcases mul_eq_zero.mp h0.symm with h3 | h3
    · exact absurd h3 h2
    · exact h3
  · intro hd
    rw [hd, mul_zero] at h
    have h0 : pureQ a b c * pureQ a' b' c' + pureQ a' b' c' * pureQ a b c = 0 := by
      rw [h]; rfl
    exact eq_neg_of_add_eq_zero_left h0

end Algebra

/-! ## §3 — the exchange on the units -/

theorem conjZ : ∀ x : ℤ, StarConj.conj x = x := fun _ => rfl

/-- **F — the units are the pure elements along the three coordinates.** -/
theorem the_units_are_pure :
    iH = pureQ (1 : ℤ) 0 0 ∧ jH = pureQ (0 : ℤ) 1 0 ∧ kH = pureQ (0 : ℤ) 0 1 := by decide

/-- **F — the exchange fixes `iH` and exchanges `jH` and `kH`.** -/
theorem swapJK_on_the_units : swapJK iH = iH ∧ swapJK jH = kH ∧ swapJK kH = jH := by decide

/-- **F — THE EXCHANGE REVERSES THE PRODUCT AND DOES NOT PRESERVE IT.** -/
theorem swapJK_reverses_and_does_not_preserve :
    swapJK (iH * jH) = swapJK jH * swapJK iH ∧ swapJK (iH * jH) ≠ swapJK iH * swapJK jH := by
  decide

/-! ## §4 — the twelve-point body in the depth-2 units -/

instance realStarConj : StarConj ℝ where
  conj := id
  conj_add := fun _ _ => rfl
  conj_neg := fun _ => rfl

theorem conjR : ∀ x : ℝ, StarConj.conj x = x := fun _ => rfl

/-- **The twelve-point body** at parameter `t`: `(0, ±1, ±t)`, `(±t, 0, ±1)`, `(±1, ±t, 0)` along
`iH, jH, kH`. -/
def body (t : ℝ) : Set (CD (CD ℝ)) :=
  {x | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    (x = pureQ 0 s₁ (s₂ * t) ∨ x = pureQ (s₂ * t) 0 s₁ ∨ x = pureQ s₁ (s₂ * t) 0)}

/-- Scaling by `t`. -/
def scaleQ (t : ℝ) (x : CD (CD ℝ)) : CD (CD ℝ) :=
  ⟨⟨t * x.re.re, t * x.re.im⟩, ⟨t * x.im.re, t * x.im.im⟩⟩

theorem scaleQ_pureQ (t a b c : ℝ) : scaleQ t (pureQ a b c) = pureQ (t * a) (t * b) (t * c) := by
  simp [scaleQ, pureQ]

/-- **F — the squared difference of two pure elements is `−d2` of their coordinates**, with `d2` the
shipped squared distance. -/
theorem square_of_difference_is_minus_d2 (a b c a' b' c' : ℝ) :
    (pureQ a b c - pureQ a' b' c') * (pureQ a b c - pureQ a' b' c')
      = (⟨⟨-(RET.Convergence.JitterbugHalfSystolePassage.d2 a b c a' b' c'), 0⟩, 0⟩ :
          CD (CD ℝ)) := by
  have hsub : pureQ a b c - pureQ a' b' c' = pureQ (a - a') (b - b') (c - c') := by
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp [pureQ, sub_eq_add_neg]
  rw [hsub, square_is_minus_the_norm conjR]
  unfold RET.Convergence.JitterbugHalfSystolePassage.d2
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -((a - a') * (a - a') + (b - b') * (b - b') + (c - c') * (c - c')) = _
  ring

/-- **F — THE EXCHANGE CARRIES `body t` ONTO `body t⁻¹` SCALED BY `t`.** -/
theorem swapJK_carries_the_body (t : ℝ) (ht : t ≠ 0) :
    swapJK '' body t = scaleQ t '' body t⁻¹ := by
  ext x
  constructor
  · rintro ⟨y, ⟨s₁, s₂, h1, h2, hy | hy | hy⟩, rfl⟩ <;> subst hy <;> rw [swapJK_pureQ]
    · refine ⟨pureQ 0 s₂ (s₁ * t⁻¹), ⟨s₂, s₁, h2, h1, Or.inl rfl⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by ring) (by ring) (by field_simp)
    · refine ⟨pureQ s₂ (s₁ * t⁻¹) 0, ⟨s₂, s₁, h2, h1, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by ring) (by field_simp) (by ring)
    · refine ⟨pureQ (s₁ * t⁻¹) 0 s₂, ⟨s₂, s₁, h2, h1, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [scaleQ_pureQ]
      exact pureQ_congr (by field_simp) (by ring) (by ring)
  · rintro ⟨y, ⟨s₁, s₂, h1, h2, hy | hy | hy⟩, rfl⟩ <;> subst hy <;> rw [scaleQ_pureQ]
    · refine ⟨pureQ 0 s₂ (s₁ * t), ⟨s₂, s₁, h2, h1, Or.inl rfl⟩, ?_⟩
      rw [swapJK_pureQ]
      exact pureQ_congr (by ring) (by ring) (by field_simp)
    · refine ⟨pureQ s₂ (s₁ * t) 0, ⟨s₂, s₁, h2, h1, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [swapJK_pureQ]
      exact pureQ_congr (by field_simp) (by ring) (by ring)
    · refine ⟨pureQ (s₁ * t) 0 s₂, ⟨s₂, s₁, h2, h1, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [swapJK_pureQ]
      exact pureQ_congr (by ring) (by field_simp) (by ring)

/-- **F — THE EXCHANGE CARRIES `body t` INTO ITSELF EXACTLY WHEN `t = 1`**, for `t > 0`. -/
theorem swapJK_preserves_the_body_iff (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ body t, swapJK x ∈ body t) ↔ t = 1 := by
  constructor
  · intro h
    have hmem : pureQ 0 1 (1 * t) ∈ body t := ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    obtain ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ := h _ hmem <;> rw [swapJK_pureQ] at hx <;>
      obtain ⟨e1, e2, e3⟩ := pureQ_inj hx
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith
    · rcases h2 with rfl | rfl <;> linarith
    · rcases h1 with rfl | rfl <;> linarith
  · rintro rfl x ⟨s₁, s₂, h1, h2, hx | hx | hx⟩ <;> subst hx <;> rw [swapJK_pureQ]
    · exact ⟨s₂, s₁, h2, h1, Or.inl (pureQ_congr rfl (by ring) (by ring))⟩
    · exact ⟨s₂, s₁, h2, h1, Or.inr (Or.inr (pureQ_congr (by ring) (by ring) rfl))⟩
    · exact ⟨s₂, s₁, h2, h1, Or.inr (Or.inl (pureQ_congr (by ring) rfl (by ring)))⟩

/-- **F — and that is the shipped equilibrium condition.** -/
theorem swapJK_preserves_the_body_iff_equilibrium (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ body t, swapJK x ∈ body t) ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t := by
  rw [swapJK_preserves_the_body_iff t ht, RET.Convergence.JitterbugHalfSystolePassage.equilibrium_iff]

/-! ## §5 — capstone -/

/-- **F (capstone) — the positions are the anticommuting units.**

(i) The trinary's profiles are the non-null depth-2 addresses, whose units are `iH`, `jH`, `kH`; each
squares to `−1`, and they pairwise anticommute.
(ii) The half-turn about each position fixes it and negates the other two; each position carries the
other two onto each other up to sign.
(iii) Two pure depth-2 elements anticommute exactly when `aa' + bb' + cc' = 0`, and the squared
difference of two pure elements is `−d2` of their coordinates.
(iv) The `jH`–`kH` exchange reverses products and does not preserve them; it fixes `iH` and exchanges
`jH`, `kH`; and conjugation reverses products.
(v) The exchange carries `body t` onto `body t⁻¹` scaled by `t`, and for `t > 0` carries `body t` into
itself exactly when `Equilibrium t`. -/
theorem the_positions_are_the_anticommuting_units :
    (∀ p : Bool × Bool, p ∈ trinaryProfiles ↔ p ≠ (false, false)) ∧
    (addrOf (false, true) = iH ∧ addrOf (true, false) = jH ∧ addrOf (true, true) = kH) ∧
    (iH * iH = negOneH ∧ jH * jH = negOneH ∧ kH * kH = negOneH) ∧
    (iH * jH = -(jH * iH) ∧ jH * kH = -(kH * jH) ∧ kH * iH = -(iH * kH)) ∧
    ((halfTurn iH iH = iH ∧ halfTurn iH jH = -jH ∧ halfTurn iH kH = -kH) ∧
      (halfTurn jH jH = jH ∧ halfTurn jH iH = -iH ∧ halfTurn jH kH = -kH) ∧
      (halfTurn kH kH = kH ∧ halfTurn kH iH = -iH ∧ halfTurn kH jH = -jH)) ∧
    (∀ a b c a' b' c' : ℝ, pureQ a b c * pureQ a' b' c' = -(pureQ a' b' c' * pureQ a b c) ↔
      a * a' + b * b' + c * c' = 0) ∧
    (∀ a b c a' b' c' : ℝ, (pureQ a b c - pureQ a' b' c') * (pureQ a b c - pureQ a' b' c')
      = (⟨⟨-(RET.Convergence.JitterbugHalfSystolePassage.d2 a b c a' b' c'), 0⟩, 0⟩ :
          CD (CD ℝ))) ∧
    (∀ x y : CD (CD ℝ), swapJK (x * y) = swapJK y * swapJK x) ∧
    (∀ x y : CD (CD ℝ), StarConj.conj (x * y) = StarConj.conj y * StarConj.conj x) ∧
    (swapJK iH = iH ∧ swapJK jH = kH ∧ swapJK kH = jH) ∧
    (swapJK (iH * jH) ≠ swapJK iH * swapJK jH) ∧
    (∀ t : ℝ, t ≠ 0 → swapJK '' body t = scaleQ t '' body t⁻¹) ∧
    (∀ t : ℝ, 0 < t → ((∀ x ∈ body t, swapJK x ∈ body t) ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t)) :=
  ⟨the_profiles_are_the_nonnull_addresses, the_positions_are_the_units,
   each_position_squares_to_minus_one, the_positions_anticommute,
   halfTurn_fixes_its_own_and_negates_the_others,
   anticommute_iff_perp conjR, square_of_difference_is_minus_d2,
   swapJK_reverses_products conjR, conj_reverses_products conjR,
   swapJK_on_the_units, swapJK_reverses_and_does_not_preserve.2,
   swapJK_carries_the_body, swapJK_preserves_the_body_iff_equilibrium⟩

/-! ## Axiom footprint -/

#print axioms the_positions_are_the_units
#print axioms each_position_squares_to_minus_one
#print axioms each_position_inverts_by_negation
#print axioms the_positions_anticommute
#print axioms no_two_positions_commute
#print axioms halfTurn_is_conjugation
#print axioms halfTurn_fixes_its_own_and_negates_the_others
#print axioms each_position_carries_the_other_two
#print axioms sym_product
#print axioms square_is_minus_the_norm
#print axioms conj_reverses_products
#print axioms swapJK_reverses_products
#print axioms anticommute_iff_perp
#print axioms the_units_are_pure
#print axioms swapJK_on_the_units
#print axioms swapJK_reverses_and_does_not_preserve
#print axioms square_of_difference_is_minus_d2
#print axioms swapJK_carries_the_body
#print axioms swapJK_preserves_the_body_iff
#print axioms swapJK_preserves_the_body_iff_equilibrium
#print axioms the_positions_are_the_anticommuting_units

end RET.Convergence.ThePositionsAreTheAnticommutingUnits
