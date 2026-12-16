/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge — on the real depth-2 level, the
  symmetric part of the product of two pure elements is minus their pairing, a positive-definite
  symmetric form; the antisymmetric part is pure, and on the two single-bit units it is twice the bridge;
  the square of any element is its central part squared minus the pairing of its pure part; conjugation
  by an element of unit norm keeps elements pure and preserves the pairing; and an element commutes with
  everything exactly when its pure part vanishes

## §1 — the pairing

`pairing x y := −½ · (xy + yx).re.re`, on `CD (CD ℝ)`. For pure elements
(`ThePositionsAreTheAnticommutingUnits.pureQ`) the symmetric product is the real scalar
`−2(aa' + bb' + cc')` (`ThePositionsAreTheAnticommutingUnits.sym_product`), so

  > `pairing_pure` — `pairing (pureQ a b c) (pureQ a' b' c') = aa' + bb' + cc'`.

It is symmetric (`pairing_symm`), additive in each argument (`pairing_add_left`, `pairing_add_right`)
and positive definite on pure elements (`pairing_pos_def`).

## §2 — the product of two pure elements splits

  > `product_splits` — `pureQ a b c · pureQ a' b' c'` is the real scalar `−pairing` plus the pure
  > element `pureQ (bc' − cb') (ca' − ac') (ab' − ba')`;

so the symmetric part `½(uv + vu)` is the real scalar `−pairing u v` (`symmetric_part_is_the_pairing`)
and the antisymmetric part `uv − vu` is the pure element with twice those coordinates
(`antisymmetric_part_is_pure`). On the single-bit units, `iH·jH − jH·iH = 2·kH` and
`iH·jH + jH·iH = 0` (`bridge_is_the_antisymmetric_part`), with `kH = iH · jH` the bridge's position.
On the carried legs of `TheGranularCouplingCarriesTheLegsOnTheirPositions`, the two legs pair to `0`,
their antisymmetric part lies on the bridge's position with coefficient `2 systole² p(1 − p)`, and the
carried passage pairs with itself to the sum of the legs' squares (`the_carried_legs_split`).

## §3 — the square

Every element is its central part plus its pure part (`decompose`), and

  > `square_splits_central_and_pairing` — `(x · x).re.re = a² − pairing v v` for
  > `x = ⟨⟨a, b⟩, ⟨c, d⟩⟩` and `v = pureQ b c d`.

## §4 — conjugation by a unit-norm element

`rotBy q x := q · x · conj q`. For any `q`, `conj q · q = q · conj q` is the real scalar `normSq q`
(`conj_mul_self`). `rotBy q` carries pure elements to pure elements (`rotBy_keeps_pure`), and scales the
pairing of two pure elements by `normSq q ²` (`rotBy_scales_the_pairing`). So at `normSq q = 1` it
preserves the pairing (`lifts_preserve_pairing`).

## §5 — the centre

  > `central_iff_real` — `x` commutes with every element of `CD (CD ℝ)` exactly when its pure part is
  > `0`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePositionsAreTheAnticommutingUnits
import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH pureQ pureQ_congr conj_CD conj_CDCD conjR sym_product)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carry carriedLegs forwardAtD returnAtS carriedLegs_split)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (systole)

/-! ## §1 — the pairing -/

/-- The **real scalar** `r` at depth 2. -/
def sc (r : ℝ) : CD (CD ℝ) := ⟨⟨r, 0⟩, 0⟩

/-- The **pairing**: minus half the central part of the symmetric product. -/
noncomputable def pairing (x y : CD (CD ℝ)) : ℝ := -(1 / 2) * (x * y + y * x).re.re

/-- **F — ON PURE ELEMENTS THE PAIRING IS `aa' + bb' + cc'`.** -/
theorem pairing_pure (a b c a' b' c' : ℝ) :
    pairing (pureQ a b c) (pureQ a' b' c') = a * a' + b * b' + c * c' := by
  unfold pairing
  rw [sym_product conjR]
  show -(1 / 2) * (-2 * (a * a' + b * b' + c * c')) = _
  ring

/-- **F — the pairing is symmetric.** -/
theorem pairing_symm (x y : CD (CD ℝ)) : pairing x y = pairing y x := by
  unfold pairing; rw [add_comm]

/-- **F — the pairing is additive in its first argument.** -/
theorem pairing_add_left (x x' y : CD (CD ℝ)) :
    pairing (x + x') y = pairing x y + pairing x' y := by
  unfold pairing
  rw [add_mul, mul_add]
  simp only [re_add]
  ring

/-- **F — and in its second.** -/
theorem pairing_add_right (x y y' : CD (CD ℝ)) :
    pairing x (y + y') = pairing x y + pairing x y' := by
  rw [pairing_symm, pairing_add_left, pairing_symm y, pairing_symm y']

/-- **F — THE PAIRING IS POSITIVE DEFINITE ON PURE ELEMENTS.** -/
theorem pairing_pos_def (a b c : ℝ) :
    0 ≤ pairing (pureQ a b c) (pureQ a b c) ∧
    (pairing (pureQ a b c) (pureQ a b c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) := by
  rw [pairing_pure]
  refine ⟨by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c], ?_, ?_⟩
  · intro h
    have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    have hc : c * c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc⟩
  · rintro ⟨rfl, rfl, rfl⟩; ring

/-! ## §2 — the product of two pure elements splits -/

/-- **F — THE PRODUCT OF TWO PURE ELEMENTS IS MINUS THEIR PAIRING PLUS A PURE ELEMENT.** -/
theorem product_splits (a b c a' b' c' : ℝ) :
    pureQ a b c * pureQ a' b' c' =
      sc (-pairing (pureQ a b c) (pureQ a' b' c')) +
        pureQ (b * c' - c * b') (c * a' - a * c') (a * b' - b * a') := by
  rw [pairing_pure]
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [sc, pureQ, re_mul, im_mul, re_add, im_add, conj_CD, conjR, sub_eq_add_neg,
      re_neg, im_neg, re_zero, im_zero] <;> ring

/-- **F — THE SYMMETRIC PART IS MINUS THE PAIRING**, a real scalar. -/
theorem symmetric_part_is_the_pairing (a b c a' b' c' : ℝ) :
    pureQ a b c * pureQ a' b' c' + pureQ a' b' c' * pureQ a b c =
      sc (-2 * pairing (pureQ a b c) (pureQ a' b' c')) := by
  rw [sym_product conjR, pairing_pure]; rfl

/-- **F — THE ANTISYMMETRIC PART IS PURE**, with twice the coordinates of the pure summand. -/
theorem antisymmetric_part_is_pure (a b c a' b' c' : ℝ) :
    pureQ a b c * pureQ a' b' c' - pureQ a' b' c' * pureQ a b c =
      pureQ (2 * (b * c' - c * b')) (2 * (c * a' - a * c')) (2 * (a * b' - b * a')) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_add, im_add,
      re_neg, im_neg] <;> ring

/-- **F — ON THE SINGLE-BIT UNITS THE ANTISYMMETRIC PART IS TWICE THE BRIDGE, AND THE SYMMETRIC PART
VANISHES.** -/
theorem bridge_is_the_antisymmetric_part :
    iH * jH - jH * iH = kH + kH ∧ iH * jH - jH * iH = 2 • kH ∧ iH * jH + jH * iH = 0 ∧
    kH = iH * jH := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — ON THE CARRIED LEGS.** The two legs pair to `0`; their antisymmetric part lies on the bridge's
position with coefficient `2 systole² p (1 − p)`; and the carried passage pairs with itself to the sum
of the two legs' squares. -/
theorem the_carried_legs_split (p : ℝ) :
    pairing (forwardAtD p) (returnAtS p) = 0 ∧
    forwardAtD p * returnAtS p - returnAtS p * forwardAtD p =
      carry 0 (2 * (systole ^ 2 * (p * (1 - p)))) 0 ∧
    pairing (carriedLegs p) (carriedLegs p) = (systole * p) ^ 2 + (systole * (1 - p)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold forwardAtD returnAtS carry; rw [pairing_pure]; ring
  · unfold forwardAtD returnAtS carry
    rw [antisymmetric_part_is_pure]
    exact pureQ_congr (by ring) (by ring) (by ring)
  · unfold carriedLegs carry; rw [pairing_pure]; ring

/-! ## §3 — the square -/

/-- The **pure part** of an element. -/
def purePart (x : CD (CD ℝ)) : CD (CD ℝ) := pureQ x.re.im x.im.re x.im.im

/-- **F — every element is its central part plus its pure part.** -/
theorem decompose (x : CD (CD ℝ)) : x = sc x.re.re + purePart x := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [sc, purePart, pureQ]

/-- **F — THE SQUARE'S CENTRAL PART IS THE CENTRAL PART SQUARED MINUS THE PAIRING OF THE PURE
PART.** -/
theorem square_splits_central_and_pairing (a b c d : ℝ) :
    ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re =
      a ^ 2 - pairing (pureQ b c d) (pureQ b c d) := by
  rw [pairing_pure]
  simp only [re_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, re_add]
  ring

/-- **F — the same, for every element.** -/
theorem square_splits (x : CD (CD ℝ)) :
    (x * x).re.re = x.re.re ^ 2 - pairing (purePart x) (purePart x) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  exact square_splits_central_and_pairing a b c d

/-! ## §4 — conjugation by a unit-norm element -/

/-- The **norm** of a depth-2 element: the sum of the squares of its four coordinates. -/
def normSq (q : CD (CD ℝ)) : ℝ := q.re.re ^ 2 + q.re.im ^ 2 + q.im.re ^ 2 + q.im.im ^ 2

/-- **Conjugation by `q`**: `x ↦ q · x · conj q`. -/
def rotBy (q x : CD (CD ℝ)) : CD (CD ℝ) := q * x * StarConj.conj q

/-- **F — an element times its conjugate, either way round, is the real scalar of its norm.** -/
theorem conj_mul_self (q : CD (CD ℝ)) :
    StarConj.conj q * q = sc (normSq q) ∧ q * StarConj.conj q = sc (normSq q) := by
  obtain ⟨⟨w, x⟩, ⟨y, z⟩⟩ := q
  constructor <;>
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [sc, normSq, re_mul, im_mul, conj_CDCD, conj_CD, conjR, sub_eq_add_neg, re_neg,
      im_neg, re_add, im_add, re_zero, im_zero] <;> ring

/-- **F — CONJUGATION KEEPS PURE ELEMENTS PURE.** -/
theorem rotBy_keeps_pure (q : CD (CD ℝ)) (a b c : ℝ) : (rotBy q (pureQ a b c)).re.re = 0 := by
  obtain ⟨⟨w, x⟩, ⟨y, z⟩⟩ := q
  simp only [rotBy, pureQ, re_mul, im_mul, conj_CDCD, conj_CD, conjR, sub_eq_add_neg, re_neg,
    im_neg, re_add, im_add]
  ring

/-- **F — CONJUGATION SCALES THE PAIRING OF PURE ELEMENTS BY THE SQUARED NORM.** -/
theorem rotBy_scales_the_pairing (q : CD (CD ℝ)) (a b c a' b' c' : ℝ) :
    pairing (rotBy q (pureQ a b c)) (rotBy q (pureQ a' b' c')) =
      normSq q ^ 2 * pairing (pureQ a b c) (pureQ a' b' c') := by
  rw [pairing_pure]
  obtain ⟨⟨w, x⟩, ⟨y, z⟩⟩ := q
  simp only [pairing, rotBy, normSq, pureQ, re_mul, im_mul, conj_CDCD, conj_CD, conjR,
    sub_eq_add_neg, re_neg, im_neg, re_add, im_add]
  ring

/-- **F — CONJUGATION BY A UNIT-NORM ELEMENT PRESERVES THE PAIRING ON PURE ELEMENTS.** -/
theorem lifts_preserve_pairing (q : CD (CD ℝ)) (hq : normSq q = 1) (a b c a' b' c' : ℝ) :
    pairing (rotBy q (pureQ a b c)) (rotBy q (pureQ a' b' c')) =
      pairing (pureQ a b c) (pureQ a' b' c') := by
  rw [rotBy_scales_the_pairing, hq, one_pow, one_mul]

/-! ## §5 — the centre -/

/-- **F — AN ELEMENT COMMUTES WITH EVERYTHING EXACTLY WHEN ITS PURE PART IS `0`.** -/
theorem central_iff_real (x : CD (CD ℝ)) :
    (∀ y : CD (CD ℝ), x * y = y * x) ↔ purePart x = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  constructor
  · intro h
    have hi := h (pureQ 1 0 0)
    have hj := h (pureQ 0 1 0)
    have i1 := congrArg (fun z : CD (CD ℝ) => z.im.re) hi
    have i2 := congrArg (fun z : CD (CD ℝ) => z.im.im) hi
    have j1 := congrArg (fun z : CD (CD ℝ) => z.im.im) hj
    simp only [pureQ, re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_add, im_add] at i1 i2 j1
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    have hd : d = 0 := by linarith
    subst hb hc hd
    rfl
  · intro h y
    have hb : b = 0 := congrArg (fun z : CD (CD ℝ) => z.re.im) h
    have hc : c = 0 := congrArg (fun z : CD (CD ℝ) => z.im.re) h
    have hd : d = 0 := congrArg (fun z : CD (CD ℝ) => z.im.im) h
    subst hb hc hd
    obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp only [re_mul, im_mul, conj_CD, conjR, sub_eq_add_neg, re_neg, im_neg,
        re_add, im_add] <;> ring

/-! ## §6 — capstone -/

/-- **F (capstone) — the symmetric part is the pairing and the antisymmetric part is the bridge.**

(i) On pure elements the pairing is `aa' + bb' + cc'`; it is symmetric and positive definite there.
(ii) The product of two pure elements is minus their pairing plus a pure element; the symmetric part is
`−2 · pairing` as a real scalar, the antisymmetric part is pure; on the single-bit units it is twice the
bridge's position `kH = iH · jH`, and their symmetric part vanishes.
(iii) On the carried legs the two legs pair to `0`, their antisymmetric part lies on the bridge's
position, and the passage pairs with itself to the sum of the legs' squares.
(iv) The square's central part is the central part squared minus the pairing of the pure part.
(v) Conjugation by a unit-norm element keeps elements pure and preserves the pairing.
(vi) An element is central exactly when its pure part vanishes. -/
theorem the_symmetric_part_is_the_pairing_and_the_antisymmetric_part_is_the_bridge :
    (∀ a b c a' b' c' : ℝ, pairing (pureQ a b c) (pureQ a' b' c') = a * a' + b * b' + c * c') ∧
    (∀ x y : CD (CD ℝ), pairing x y = pairing y x) ∧
    (∀ a b c : ℝ, 0 ≤ pairing (pureQ a b c) (pureQ a b c) ∧
      (pairing (pureQ a b c) (pureQ a b c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0)) ∧
    (∀ a b c a' b' c' : ℝ, pureQ a b c * pureQ a' b' c' =
      sc (-pairing (pureQ a b c) (pureQ a' b' c')) +
        pureQ (b * c' - c * b') (c * a' - a * c') (a * b' - b * a')) ∧
    (∀ a b c a' b' c' : ℝ, pureQ a b c * pureQ a' b' c' - pureQ a' b' c' * pureQ a b c =
      pureQ (2 * (b * c' - c * b')) (2 * (c * a' - a * c')) (2 * (a * b' - b * a'))) ∧
    (iH * jH - jH * iH = 2 • kH ∧ iH * jH + jH * iH = 0 ∧ kH = iH * jH) ∧
    (∀ p : ℝ, pairing (forwardAtD p) (returnAtS p) = 0 ∧
      forwardAtD p * returnAtS p - returnAtS p * forwardAtD p =
        carry 0 (2 * (systole ^ 2 * (p * (1 - p)))) 0) ∧
    (∀ a b c d : ℝ, ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re =
      a ^ 2 - pairing (pureQ b c d) (pureQ b c d)) ∧
    (∀ q : CD (CD ℝ), normSq q = 1 → ∀ a b c a' b' c' : ℝ,
      (rotBy q (pureQ a b c)).re.re = 0 ∧
      pairing (rotBy q (pureQ a b c)) (rotBy q (pureQ a' b' c')) =
        pairing (pureQ a b c) (pureQ a' b' c')) ∧
    (∀ x : CD (CD ℝ), (∀ y : CD (CD ℝ), x * y = y * x) ↔ purePart x = 0) :=
  ⟨pairing_pure, pairing_symm, pairing_pos_def, product_splits, antisymmetric_part_is_pure,
   ⟨bridge_is_the_antisymmetric_part.2.1, bridge_is_the_antisymmetric_part.2.2.1,
    bridge_is_the_antisymmetric_part.2.2.2⟩,
   fun p => ⟨(the_carried_legs_split p).1, (the_carried_legs_split p).2.1⟩,
   square_splits_central_and_pairing,
   fun q hq a b c a' b' c' => ⟨rotBy_keeps_pure q a b c, lifts_preserve_pairing q hq a b c a' b' c'⟩,
   central_iff_real⟩

/-! ## Axiom footprint -/

#print axioms pairing_pure
#print axioms pairing_symm
#print axioms pairing_add_left
#print axioms pairing_add_right
#print axioms pairing_pos_def
#print axioms product_splits
#print axioms symmetric_part_is_the_pairing
#print axioms antisymmetric_part_is_pure
#print axioms bridge_is_the_antisymmetric_part
#print axioms the_carried_legs_split
#print axioms decompose
#print axioms square_splits_central_and_pairing
#print axioms square_splits
#print axioms conj_mul_self
#print axioms rotBy_keeps_pure
#print axioms rotBy_scales_the_pairing
#print axioms lifts_preserve_pairing
#print axioms central_iff_real
#print axioms the_symmetric_part_is_the_pairing_and_the_antisymmetric_part_is_the_bridge

end RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
