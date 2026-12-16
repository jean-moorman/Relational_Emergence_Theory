/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFibreAndTheBaseAreWhatCommutesAndWhatAnticommutesWithAPosition — at depth 2 the elements
  commuting with a position are the old half of the doubling and those anticommuting with it are the
  adjoined half; counted on the non-null addresses the null part, the commuting part, the
  anticommuting part and the whole number `0, 1, 2, 3`, which are `hopfStem 0`, `hopfFiber 1`,
  `hopfTarget 1` and `hopfSource 1`; the quotients over the whole are `0, 1/3, 2/3, 1`, and the whole
  over the anticommuting part is `3/2`

## §1 — what commutes with a position, and what anticommutes with it

On `HH = CD (CD ℤ)` an element commutes with `iH` exactly when its adjoined half vanishes
(`commutes_with_i_iff`), and anticommutes with `iH` exactly when its old half vanishes
(`anticommutes_with_i_iff`). On the addresses (`TrinaryIsTheDepthTwoBitAddress.addrOf`): `addrOf p`
commutes with `iH` exactly when the second-doubling bit `p.1` is clear, and anticommutes exactly when
it is set (`address_commutes_with_i_iff`, `address_anticommutes_with_i_iff`). Every non-null address
either commutes or anticommutes with every position (`each_address_commutes_or_anticommutes`), and
for each of the three positions `posH n` exactly one non-null address commutes with it and exactly
two anticommute with it (`one_commutes_and_two_anticommute`) — the same counts at every position.

## §2 — the four parts

On the non-null addresses:

* `nullPart` — those commuting with all three positions: none;
* `fibrePart` — those commuting with `iH`: `{(false, true)}`;
* `basePart` — those anticommuting with `iH`: `{(true, false), (true, true)}`;
* `wholePart` — all of them.

They number `0, 1, 2, 3` (`the_four_parts_count`); `fibrePart` and `basePart` are disjoint with union
`wholePart` (`fibre_and_base_partition_the_whole`). The counts are `hopfStem 0`, `hopfStem 1`,
`doublingDim 1 = hopfStem 2 − hopfStem 1` and `hopfStem 2`, and equally `hopfFiber 1`,
`hopfTarget 1`, `hopfSource 1` (`the_counts_are_the_depth_one_fibration`). The base part is the
adjoined half of the second doubling, which is a copy of the whole of depth 1
(`TrinaryIsTheDepthTwoBitAddress.new_count_is_the_previous_total`).

## §3 — conjugating a position

Conjugating `iH` by any depth-2 element lands in the span of the three positions: the real
coordinate of `x · iH · x̄` vanishes (`conjugating_i_stays_in_the_positions_span`). On the 24
constructed units (`BinaryTetrahedralUnits`), the units whose conjugation fixes `iU` are exactly those
in the old half — `±1, ±i` (`stabiliser_of_i_is_the_old_half`, four of them), and conjugation carries
`iU` onto exactly the six signed positions (`orbit_of_i_is_the_signed_positions`); `24 = 4 · 6`.

## §4 — the quotients

Over `hopfStem 2`, which is `WeldIsCarryNotErasure.base`, the four counts give `0, 1/3, 2/3, 1`
(`the_quotients_over_the_whole`), and `hopfStem 2 / (hopfStem 2 − hopfStem 1) = 3/2`
(`whole_over_base_is_three_halves`). `HopfChargeColorMode`'s three literals `fiberDim`, `baseDim`,
`totalDim` equal the counts of `fibrePart`, `basePart`, `wholePart`
(`the_literals_are_the_counts`), so its `chargeOfComponent` divides by `hopfStem 2` and its ratio
`totalDim / baseDim` is `hopfStem 2 / (hopfStem 2 − hopfStem 1)`.

## §5 — the weights at depth 3 take the same four values

The weights of the depth-3 addresses (`TrinaryIsTheDepthTwoBitAddress.wt`) take exactly the values
`0, 1, 2, 3` (`depth_three_weights_are_the_four_counts`), with strata `1, 3, 3, 1`; the largest weight
is the number of weight-one addresses, which is `hopfStem 2`. The weight-one triple and the depth-2
position triple share two members and differ at one
(`TrinaryIsTheDepthTwoBitAddress.the_two_triples_differ_at_one`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAspectRotatesTheThreePositions
import RET.Convergence.HopfStemFromDoublingDepth
import RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheFibreAndTheBaseAreWhatCommutesAndWhatAnticommutesWithAPosition

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf addr3 wt lowerTriple upperTriple)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH conj_CD conjZ)
open RET.Convergence.TheAspectRotatesTheThreePositions (posH)
open RET.Convergence.HopfStemFromDoublingDepth
  (hopfStem doublingDim hopfFiber hopfTarget hopfSource)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)

/-! ## §1 — what commutes with a position, and what anticommutes with it -/

theorem mul_i_coords (a b c d : ℤ) :
    (⟨⟨a, b⟩, ⟨c, d⟩⟩ : HH) * iH = ⟨⟨-b, a⟩, ⟨d, -c⟩⟩ := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [iH, iC, re_mul, im_mul, conj_CD, conjZ, re_zero, im_zero, re_neg, im_neg, sub_eq_add_neg, re_add, im_add] <;> ring

theorem i_mul_coords (a b c d : ℤ) :
    iH * (⟨⟨a, b⟩, ⟨c, d⟩⟩ : HH) = ⟨⟨-b, a⟩, ⟨-d, c⟩⟩ := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [iH, iC, re_mul, im_mul, conj_CD, conjZ, re_zero, im_zero, re_neg, im_neg, sub_eq_add_neg, re_add, im_add] <;> ring

/-- **F — an element commutes with `iH` exactly when its adjoined half vanishes.** -/
theorem commutes_with_i_iff (x : HH) : x * iH = iH * x ↔ x.im = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  rw [mul_i_coords, i_mul_coords]
  constructor
  · intro h
    have h1 := congrArg (fun z : HH => z.im.re) h
    have h2 := congrArg (fun z : HH => z.im.im) h
    simp only at h1 h2
    exact CD.ext (by simp; omega) (by simp; omega)
  · intro h
    have hc : c = 0 := congrArg CD.re h
    have hd : d = 0 := congrArg CD.im h
    subst hc; subst hd
    simp

/-- **F — an element anticommutes with `iH` exactly when its old half vanishes.** -/
theorem anticommutes_with_i_iff (x : HH) : x * iH = -(iH * x) ↔ x.re = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  rw [mul_i_coords, i_mul_coords]
  constructor
  · intro h
    have h1 := congrArg (fun z : HH => z.re.re) h
    have h2 := congrArg (fun z : HH => z.re.im) h
    simp only [re_neg, im_neg] at h1 h2
    exact CD.ext (by simp; omega) (by simp; omega)
  · intro h
    have ha : a = 0 := congrArg CD.re h
    have hb : b = 0 := congrArg CD.im h
    subst ha; subst hb
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp

/-- **F — an address commutes with `iH` exactly when its second-doubling bit is clear.** -/
theorem address_commutes_with_i_iff (p : Bool × Bool) :
    addrOf p * iH = iH * addrOf p ↔ p.1 = false := by
  revert p; decide

/-- **F — an address anticommutes with `iH` exactly when its second-doubling bit is set.** -/
theorem address_anticommutes_with_i_iff (p : Bool × Bool) :
    addrOf p * iH = -(iH * addrOf p) ↔ p.1 = true := by
  revert p; decide

/-- **F — every non-null address commutes or anticommutes with every position.** -/
theorem each_address_commutes_or_anticommutes :
    ∀ p : Bool × Bool, p ≠ (false, false) → ∀ n : Fin 3,
      addrOf p * posH n = posH n * addrOf p ∨ addrOf p * posH n = -(posH n * addrOf p) := by
  decide

/-- **F — at each of the three positions, exactly one non-null address commutes with it and exactly
two anticommute with it.** -/
theorem one_commutes_and_two_anticommute :
    ∀ n : Fin 3,
      (Finset.univ.filter (fun p : Bool × Bool =>
        p ≠ (false, false) ∧ addrOf p * posH n = posH n * addrOf p)).card = 1 ∧
      (Finset.univ.filter (fun p : Bool × Bool =>
        addrOf p * posH n = -(posH n * addrOf p))).card = 2 := by
  decide

/-! ## §2 — the four parts -/

/-- The non-null addresses commuting with all three positions. -/
def nullPart : Finset (Bool × Bool) :=
  Finset.univ.filter (fun p => p ≠ (false, false) ∧ ∀ n : Fin 3, addrOf p * posH n = posH n * addrOf p)

/-- The non-null addresses commuting with `iH`. -/
def fibrePart : Finset (Bool × Bool) :=
  Finset.univ.filter (fun p => p ≠ (false, false) ∧ addrOf p * iH = iH * addrOf p)

/-- The addresses anticommuting with `iH`. -/
def basePart : Finset (Bool × Bool) :=
  Finset.univ.filter (fun p => addrOf p * iH = -(iH * addrOf p))

/-- The non-null addresses. -/
def wholePart : Finset (Bool × Bool) :=
  Finset.univ.filter (fun p => p ≠ (false, false))

/-- **F — the four parts, listed.** -/
theorem the_four_parts :
    nullPart = ∅ ∧ fibrePart = {(false, true)} ∧ basePart = {(true, false), (true, true)} ∧
    wholePart = {(false, true), (true, false), (true, true)} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — they number `0, 1, 2, 3`.** -/
theorem the_four_parts_count :
    nullPart.card = 0 ∧ fibrePart.card = 1 ∧ basePart.card = 2 ∧ wholePart.card = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the fibre part and the base part are disjoint, with union the whole.** -/
theorem fibre_and_base_partition_the_whole :
    Disjoint fibrePart basePart ∧ fibrePart ∪ basePart = wholePart ∧
    fibrePart.card + basePart.card = wholePart.card := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — the base part is the adjoined half of the second doubling**, the addresses with the
second-doubling bit set, and it has as many members as the whole of depth 1. -/
theorem the_base_part_is_the_adjoined_half :
    basePart = Finset.univ.filter (fun p : Bool × Bool => p.1 = true) ∧
    basePart.card = Fintype.card Bool := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — the fibre part is the non-null address of the old half**, a copy of the depth-1 level. -/
theorem the_fibre_part_is_the_old_halfs_nonnull_address :
    fibrePart = Finset.univ.filter (fun p : Bool × Bool => p.1 = false ∧ p ≠ (false, false)) := by
  decide

/-- **F — THE COUNTS ARE THE DEPTH-1 FIBRATION'S DIMENSIONS.** The four counts are `hopfStem 0`,
`hopfStem 1`, `doublingDim 1 = hopfStem 2 − hopfStem 1` and `hopfStem 2`; and the fibre, base and
whole counts are `hopfFiber 1`, `hopfTarget 1` and `hopfSource 1`. -/
theorem the_counts_are_the_depth_one_fibration :
    nullPart.card = hopfStem 0 ∧
    fibrePart.card = hopfStem 1 ∧
    basePart.card = doublingDim 1 ∧
    basePart.card = hopfStem 2 - hopfStem 1 ∧
    wholePart.card = hopfStem 2 ∧
    fibrePart.card = hopfFiber 1 ∧
    basePart.card = hopfTarget 1 ∧
    wholePart.card = hopfSource 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §3 — conjugating a position -/

/-- **F — conjugating `iH` by any depth-2 element lands in the positions' span**: the real
coordinate of `x · iH · x̄` vanishes. -/
theorem conjugating_i_stays_in_the_positions_span (x : HH) :
    ((x * iH) * StarConj.conj x).re.re = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  simp only [iH, iC, re_mul, im_mul, conj_CD, ThePositionsAreTheAnticommutingUnits.conj_CDCD, conjZ,
    re_zero, im_zero, re_neg, im_neg, sub_eq_add_neg, re_add, im_add]
  ring

open RET.Neuro.BinaryTetrahedralUnits in
open RET.Neuro.TheCoverMapIsConjugation (conjAct) in
/-- **F — the units whose conjugation fixes `iU` are exactly the units in the old half**, `±1, ±i`. -/
theorem stabiliser_of_i_is_the_old_half :
    (∀ q ∈ units, conjAct q iU = iU ↔ (q.c = 0 ∧ q.d = 0)) ∧
    units.filter (fun q => decide (conjAct q iU = iU)) = [one, negOne, iU, ⟨0, -2, 0, 0⟩] := by
  refine ⟨?_, ?_⟩ <;> decide

open RET.Neuro.BinaryTetrahedralUnits in
open RET.Neuro.TheCoverMapIsConjugation (conjAct) in
/-- **F — conjugation carries `iU` onto exactly the six signed positions.** -/
theorem orbit_of_i_is_the_signed_positions :
    (∀ q ∈ units, conjAct q iU ∈ [iU, mul negOne iU, jU, mul negOne jU, kU, mul negOne kU]) ∧
    (∀ y ∈ [iU, mul negOne iU, jU, mul negOne jU, kU, mul negOne kU], ∃ q ∈ units, conjAct q iU = y) ∧
    (units.map (fun q => conjAct q iU)).dedup.length = 6 ∧
    units.length = 4 * 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §4 — the quotients -/

/-- **F — the whole count is `base`.** -/
theorem the_whole_is_base : wholePart.card = base := by
  rw [base_eq_three]; decide

/-- **F — the four counts over the whole are `0, 1/3, 2/3, 1`.** -/
theorem the_quotients_over_the_whole :
    (nullPart.card : ℚ) / wholePart.card = 0 ∧
    (fibrePart.card : ℚ) / wholePart.card = 1 / 3 ∧
    (basePart.card : ℚ) / wholePart.card = 2 / 3 ∧
    (wholePart.card : ℚ) / wholePart.card = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := the_four_parts_count
  rw [h0, h1, h2, h3]
  norm_num

/-- **F — the whole over the base part is `3/2`, which is `hopfStem 2 / (hopfStem 2 − hopfStem 1)`.** -/
theorem whole_over_base_is_three_halves :
    (wholePart.card : ℚ) / basePart.card = 3 / 2 ∧
    (wholePart.card : ℚ) / basePart.card =
      (hopfStem 2 : ℚ) / ((hopfStem 2 - hopfStem 1 : ℕ) : ℚ) := by
  obtain ⟨_, _, h2, h3⟩ := the_four_parts_count
  have hs2 : hopfStem 2 = 3 := by decide
  have hs1 : hopfStem 1 = 1 := by decide
  rw [h2, h3, hs2, hs1]
  norm_num

open RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode
  (fiberDim baseDim totalDim chargeOfComponent) in
/-- **F — `HopfChargeColorMode`'s literals are the counts.** `fiberDim`, `baseDim`, `totalDim` are
the counts of the fibre, base and whole parts, i.e. `hopfStem 1`, `hopfStem 2 − hopfStem 1`,
`hopfStem 2`; `chargeOfComponent` divides by `hopfStem 2`; and `totalDim / baseDim` is
`hopfStem 2 / (hopfStem 2 − hopfStem 1)`. -/
theorem the_literals_are_the_counts :
    fiberDim = (fibrePart.card : ℚ) ∧
    baseDim = (basePart.card : ℚ) ∧
    totalDim = (wholePart.card : ℚ) ∧
    fiberDim = (hopfStem 1 : ℚ) ∧
    baseDim = ((hopfStem 2 - hopfStem 1 : ℕ) : ℚ) ∧
    totalDim = (hopfStem 2 : ℚ) ∧
    (∀ d : ℚ, chargeOfComponent d = d / (hopfStem 2 : ℚ)) ∧
    totalDim / baseDim = (hopfStem 2 : ℚ) / ((hopfStem 2 - hopfStem 1 : ℕ) : ℚ) := by
  obtain ⟨_, h1, h2, h3⟩ := the_four_parts_count
  have hs2 : hopfStem 2 = 3 := by decide
  have hs1 : hopfStem 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; norm_num [baseDim]
  · rw [h3]; norm_num [totalDim]
  · rw [hs1]; norm_num [fiberDim]
  · rw [hs2, hs1]; norm_num [baseDim]
  · rw [hs2]; norm_num [totalDim]
  · intro d; rw [hs2]; norm_num [chargeOfComponent, totalDim]
  · rw [hs2, hs1]; norm_num [totalDim, baseDim]

/-! ## §5 — the weights at depth 3 take the same four values -/

/-- **F — the depth-3 weights take exactly the four counts as values**, with strata `1, 3, 3, 1`,
and the largest weight is the number of weight-one addresses, `hopfStem 2`. -/
theorem depth_three_weights_are_the_four_counts :
    Finset.univ.image wt = {nullPart.card, fibrePart.card, basePart.card, wholePart.card} ∧
    ((Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 0)).card = 1 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1)).card = 3 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 2)).card = 3 ∧
      (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 3)).card = 1) ∧
    (Finset.univ.filter (fun p : Bool × Bool × Bool => wt p = 1)).card = hopfStem 2 ∧
    (∀ p : Bool × Bool × Bool, wt p ≤ hopfStem 2) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the fibre and the base are what commutes and what anticommutes with a
position.**

(i) At depth 2 an element commutes with `iH` exactly when its adjoined half vanishes and
anticommutes with it exactly when its old half vanishes; on the addresses this is the second-doubling
bit clear or set; at each of the three positions one non-null address commutes and two anticommute.
(ii) The non-null addresses commuting with every position, commuting with `iH`, anticommuting with
`iH`, and all of them number `0, 1, 2, 3`; the second and third partition the fourth; the counts are
`hopfStem 0`, `hopfFiber 1 = hopfStem 1`, `hopfTarget 1 = hopfStem 2 − hopfStem 1`,
`hopfSource 1 = hopfStem 2`.
(iii) Conjugating `iH` stays in the positions' span; on the 24 units its stabiliser is the old half,
four units, and its orbit the six signed positions.
(iv) Over the whole, `hopfStem 2 = base`, the counts give `0, 1/3, 2/3, 1`; the whole over the base
part is `3/2`; and `HopfChargeColorMode`'s `fiberDim`, `baseDim`, `totalDim` are these counts.
(v) The depth-3 weights take exactly these four values, with strata `1, 3, 3, 1`, and the largest is
the number of weight-one addresses. -/
theorem the_fibre_and_the_base_are_what_commutes_and_what_anticommutes_with_a_position :
    (∀ x : HH, x * iH = iH * x ↔ x.im = 0) ∧
    (∀ x : HH, x * iH = -(iH * x) ↔ x.re = 0) ∧
    (∀ p : Bool × Bool, addrOf p * iH = iH * addrOf p ↔ p.1 = false) ∧
    (∀ p : Bool × Bool, addrOf p * iH = -(iH * addrOf p) ↔ p.1 = true) ∧
    (nullPart.card = hopfStem 0 ∧ fibrePart.card = hopfFiber 1 ∧ basePart.card = hopfTarget 1 ∧
      wholePart.card = hopfSource 1) ∧
    (fibrePart.card = hopfStem 1 ∧ basePart.card = hopfStem 2 - hopfStem 1 ∧
      wholePart.card = hopfStem 2) ∧
    (Disjoint fibrePart basePart ∧ fibrePart ∪ basePart = wholePart) ∧
    (∀ x : HH, ((x * iH) * StarConj.conj x).re.re = 0) ∧
    wholePart.card = base ∧
    ((nullPart.card : ℚ) / wholePart.card = 0 ∧ (fibrePart.card : ℚ) / wholePart.card = 1 / 3 ∧
      (basePart.card : ℚ) / wholePart.card = 2 / 3 ∧ (wholePart.card : ℚ) / wholePart.card = 1) ∧
    (wholePart.card : ℚ) / basePart.card = 3 / 2 ∧
    (RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode.fiberDim =
        (fibrePart.card : ℚ) ∧
      RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode.baseDim =
        (basePart.card : ℚ) ∧
      RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode.totalDim =
        (wholePart.card : ℚ)) ∧
    Finset.univ.image wt = {nullPart.card, fibrePart.card, basePart.card, wholePart.card} :=
  ⟨commutes_with_i_iff, anticommutes_with_i_iff, address_commutes_with_i_iff,
   address_anticommutes_with_i_iff,
   ⟨the_counts_are_the_depth_one_fibration.1, the_counts_are_the_depth_one_fibration.2.2.2.2.2.1,
    the_counts_are_the_depth_one_fibration.2.2.2.2.2.2.1,
    the_counts_are_the_depth_one_fibration.2.2.2.2.2.2.2⟩,
   ⟨the_counts_are_the_depth_one_fibration.2.1, the_counts_are_the_depth_one_fibration.2.2.2.1,
    the_counts_are_the_depth_one_fibration.2.2.2.2.1⟩,
   ⟨fibre_and_base_partition_the_whole.1, fibre_and_base_partition_the_whole.2.1⟩,
   conjugating_i_stays_in_the_positions_span, the_whole_is_base, the_quotients_over_the_whole,
   whole_over_base_is_three_halves.1,
   ⟨the_literals_are_the_counts.1, the_literals_are_the_counts.2.1,
    the_literals_are_the_counts.2.2.1⟩,
   depth_three_weights_are_the_four_counts.1⟩

/-! ## Axiom footprint -/

#print axioms commutes_with_i_iff
#print axioms anticommutes_with_i_iff
#print axioms address_commutes_with_i_iff
#print axioms address_anticommutes_with_i_iff
#print axioms each_address_commutes_or_anticommutes
#print axioms one_commutes_and_two_anticommute
#print axioms the_four_parts
#print axioms the_four_parts_count
#print axioms fibre_and_base_partition_the_whole
#print axioms the_base_part_is_the_adjoined_half
#print axioms the_fibre_part_is_the_old_halfs_nonnull_address
#print axioms the_counts_are_the_depth_one_fibration
#print axioms conjugating_i_stays_in_the_positions_span
#print axioms stabiliser_of_i_is_the_old_half
#print axioms orbit_of_i_is_the_signed_positions
#print axioms the_whole_is_base
#print axioms the_quotients_over_the_whole
#print axioms whole_over_base_is_three_halves
#print axioms the_literals_are_the_counts
#print axioms depth_three_weights_are_the_four_counts
#print axioms the_fibre_and_the_base_are_what_commutes_and_what_anticommutes_with_a_position

end RET.Convergence.TheFibreAndTheBaseAreWhatCommutesAndWhatAnticommutesWithAPosition
