/-
Copyright (c) 2026 RET program. GPL-3.0.

# ThePositionsTheAspectsAndTheCosetsAreOneThree — the odd part of `hopfCard 2` is `base`; the
  aspect's three values, the three cosets of the Lipschitz units, and the three product-preserving
  rotations of the depth-2 positions are one `ℤ/3`, carried to one another equivariantly by the
  aspect; and doubling the coordinates carries the depth-2 product onto the units' product, the
  depth-2 positions onto the units' positions

## §1 — the count

`hopfCard 2 = 24` (`HopfCardinalityFromBernoulli.hopfCard_nu`) is the number of constructed units
(`hopfCard_two_is_the_unit_count`); it is `2³ · base`, `base` divides it once and `base²` does not,
`base` is its only odd prime divisor, and the quotient by `base` is the number of Lipschitz units
(`the_odd_part_of_hopfCard_two_is_base`). The aspect takes `base` values, and `base` is the number of
non-null depth-2 addresses, `hopfStem 2`.

## §2 — the cosets are the fibres of the aspect

Two units have the same aspect shift (`TheAspectRotatesTheThreePositions.shift`) exactly when they lie
in one coset of the Lipschitz units (`same_shift_iff_same_coset`); the three cosets have eight units
each, and the complement `omegaPow` meets each once (`the_complement_meets_each_coset_once`).
Conjugation by a unit carries `iU` to the position its shift names, up to sign
(`a_unit_carries_i_to_its_shift`). The shift is additive (`shift_mul`), so the coset of `g·q` carries
`iU` to the position `shift g` past that of `q`, and conjugation by `g` carries the position of `q`'s
coset to that position (`the_correspondence_is_equivariant`).

## §3 — the product-preserving rotations of the positions are the translations

`transl s` is the translation `n ↦ n + s` of `Fin 3`. A permutation of the depth-2 positions
preserves every product exactly when it is a translation (`product_preserving_iff_translation`), and
the translation by `s` is the unique one (`translation_unique`). For every unit `q`, conjugation by
`q` moves each position of the units as `transl (shift q)` moves the depth-2 positions
(`conjugation_is_the_translation_by_the_shift`); `q ↦ transl (shift q)` respects composition and is
the identity exactly on the Lipschitz units (`the_rotation_of_a_unit`).

## §4 — the two carriers of the positions are one

`double x` writes a depth-2 element in the units' doubled coordinates. It carries the depth-2 product
to the units' product (`double_mul`), the depth-2 positions `posH n` to the units' positions `pos n`
(`double_posH`), and the eight signed depth-2 addresses onto the Lipschitz units
(`double_signed_addresses_are_the_lipschitz_units`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAspectRotatesTheThreePositions
import RET.Convergence.HopfCardinalityFromBernoulli
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ThePositionsTheAspectsAndTheCosetsAreOneThree

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect aspect_kernel)
open RET.Neuro.TheCoverMapIsConjugation (conjAct)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Convergence.TheHurwitzUnitsSplitOverTheAspect (omegaPow)
open RET.Convergence.TheAspectRotatesTheThreePositions
  (pos shift posH permH shift_mul conjugation_on_positions_is_rot_aspect permH_on_the_positions
   permuting_positions_preserves_iff_even_and_reverses_iff_odd perm3_cases cyc)
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard hopfCard_nu)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CD HH iH jH re_mul im_mul re_neg im_neg re_add im_add re_zero im_zero)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH conj_CD conjZ)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf)

/-! ## §1 — the count -/

/-- **F — `hopfCard 2` is the number of constructed units.** -/
theorem hopfCard_two_is_the_unit_count : hopfCard 2 = units.length := by
  rw [hopfCard_nu, units_card]

/-- **F — THE ODD PART OF `hopfCard 2` IS `base`.** `hopfCard 2 = 2³ · base`; `base` divides it and
`base²` does not; every odd prime divisor is `base`; and the quotient by `base` is the number of
Lipschitz units. -/
theorem the_odd_part_of_hopfCard_two_is_base :
    hopfCard 2 = 2 ^ 3 * base ∧
    base ∣ hopfCard 2 ∧ ¬ base ^ 2 ∣ hopfCard 2 ∧
    (∀ p : ℕ, p.Prime → Odd p → p ∣ hopfCard 2 → p = base) ∧
    hopfCard 2 = base * lipschitz.length := by
  have h24 : hopfCard 2 = 24 := hopfCard_nu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h24, base_eq_three]; norm_num
  · rw [h24, base_eq_three]; norm_num
  · rw [h24, base_eq_three]; norm_num
  · intro p hp ho hd
    rw [hopfCard_two_is_the_unit_count] at hd
    exact RET.Neuro.WeldIsCarryNotErasure.base_is_unique_odd_prime_divisor p hp ho hd
  · rw [h24, base_eq_three]; decide

/-- **F — the aspect takes `base` values, and `base` is the number of non-null depth-2 addresses.** -/
theorem the_aspect_count_is_the_position_count :
    (units.map aspect).dedup.length = base ∧ base = hopfStem 2 ∧
    (Finset.univ.filter (fun p : Bool × Bool => p ≠ (false, false))).card = base := by
  refine ⟨RET.Convergence.TheAspectRotatesTheThreePositions.aspect_image_card, ?_, ?_⟩
  · rw [base_eq_three]; decide
  · rw [base_eq_three]; decide

/-! ## §2 — the cosets are the fibres of the aspect -/

/-- **F — two units have the same shift exactly when they lie in one coset of the Lipschitz
units.** -/
theorem same_shift_iff_same_coset :
    ∀ q ∈ units, ∀ r ∈ units, shift q = shift r ↔ mul (conj r) q ∈ lipschitz := by
  decide

/-- **F — the shift vanishes exactly on the Lipschitz units.** -/
theorem shift_zero_iff_lipschitz : ∀ q ∈ units, shift q = 0 ↔ q ∈ lipschitz := by decide

/-- **F — each shift value is carried by eight units, and by exactly one power of `omega`.** -/
theorem the_complement_meets_each_coset_once :
    (∀ s : Fin 3, (units.filter (fun q => decide (shift q = s))).length = 8) ∧
    (∀ s : Fin 3, ∃ n : Fin 3, shift (omegaPow n) = s) ∧
    (∀ m n : Fin 3, shift (omegaPow m) = shift (omegaPow n) → m = n) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — conjugation by a unit carries `iU` to the position its shift names, up to sign.** -/
theorem a_unit_carries_i_to_its_shift :
    ∀ q ∈ units, conjAct q iU = pos (shift q) ∨ conjAct q iU = mul negOne (pos (shift q)) := by
  intro q hq
  have h := conjugation_on_positions_is_rot_aspect q hq 0
  simpa [pos] using h

/-- **F — THE CORRESPONDENCE IS EQUIVARIANT.** The shift of `g·q` is `shift g + shift q`, and
conjugation by `g` carries the position named by `shift q` to the position named by
`shift (g·q)`, up to sign. -/
theorem the_correspondence_is_equivariant :
    ∀ g ∈ units, ∀ q ∈ units,
      shift (mul g q) = shift g + shift q ∧
      (conjAct g (pos (shift q)) = pos (shift (mul g q)) ∨
        conjAct g (pos (shift q)) = mul negOne (pos (shift (mul g q)))) := by
  intro g hg q hq
  have hs := shift_mul g hg q hq
  refine ⟨hs, ?_⟩
  rw [hs, add_comm]
  exact conjugation_on_positions_is_rot_aspect g hg (shift q)

/-! ## §3 — the product-preserving rotations of the positions are the translations -/

/-- The translation `n ↦ n + s` of the three positions. -/
def transl (s : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight s

theorem transl_apply (s n : Fin 3) : transl s n = n + s := rfl

/-- **F — the cycle of `TheAspectRotatesTheThreePositions` is the translation by `1`.** -/
theorem cyc_is_transl_one : cyc = transl 1 := by decide

/-- **F — A PERMUTATION OF THE DEPTH-2 POSITIONS PRESERVES EVERY PRODUCT EXACTLY WHEN IT IS A
TRANSLATION.** -/
theorem product_preserving_iff_translation (σ : Equiv.Perm (Fin 3)) :
    (∀ x y : HH, permH σ (x * y) = permH σ x * permH σ y) ↔ ∃ s : Fin 3, σ = transl s := by
  rw [(permuting_positions_preserves_iff_even_and_reverses_iff_odd σ).1]
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **F — and the translation is determined by its shift.** -/
theorem translation_unique : ∀ s t : Fin 3, transl s = transl t → s = t := by decide

/-- **F — CONJUGATION BY A UNIT IS THE TRANSLATION BY ITS SHIFT.** It moves each position of the
units to the position `transl (shift q)` names, up to sign, and `permH (transl (shift q))` moves each
depth-2 position to the same index. -/
theorem conjugation_is_the_translation_by_the_shift :
    ∀ q ∈ units, ∀ n : Fin 3,
      (conjAct q (pos n) = pos (transl (shift q) n) ∨
        conjAct q (pos n) = mul negOne (pos (transl (shift q) n))) ∧
      permH (transl (shift q)) (posH n) = posH (transl (shift q) n) := by
  intro q hq n
  exact ⟨conjugation_on_positions_is_rot_aspect q hq n, permH_on_the_positions _ n⟩

/-- **F — the rotation of a unit respects composition and is the identity exactly on the Lipschitz
units.** -/
theorem the_rotation_of_a_unit :
    (∀ g ∈ units, ∀ q ∈ units, transl (shift (mul g q)) = transl (shift q) * transl (shift g)) ∧
    (∀ q ∈ units, transl (shift q) = 1 ↔ q ∈ lipschitz) := by
  refine ⟨?_, ?_⟩
  · intro g hg q hq
    rw [shift_mul g hg q hq]
    ext n
    simp [transl, Equiv.Perm.mul_apply, add_assoc, add_comm (shift g)]
  · intro q hq
    rw [← shift_zero_iff_lipschitz q hq]
    constructor
    · intro h
      have := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
      simpa [transl] using this
    · intro h; rw [h]; decide

/-! ## §4 — the two carriers of the positions are one -/

/-- A depth-2 element in the units' doubled coordinates. -/
def double (x : HH) : HQ := ⟨2 * x.re.re, 2 * x.re.im, 2 * x.im.re, 2 * x.im.im⟩

theorem half_of_four (k : ℤ) : (2 * (2 * k)) / 2 = 2 * k := by omega

/-- **F — doubling the coordinates carries the depth-2 product to the units' product.** -/
theorem double_mul (x y : HH) : double (x * y) = mul (double x) (double y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  simp only [double, mul, re_mul, im_mul, conj_CD, conjZ, re_neg, im_neg, re_add, im_add,
    sub_eq_add_neg]
  congr 1
  · rw [show 2 * a * (2 * a') + -(2 * b * (2 * b')) + -(2 * c * (2 * c')) + -(2 * d * (2 * d'))
        = 2 * (2 * (a * a' + -(b * b') + -(c * c') + -(d * d'))) by ring, half_of_four]; ring
  · rw [show 2 * a * (2 * b') + 2 * b * (2 * a') + 2 * c * (2 * d') + -(2 * d * (2 * c'))
        = 2 * (2 * (a * b' + b * a' + c * d' + -(d * c'))) by ring, half_of_four]; ring
  · rw [show 2 * a * (2 * c') + -(2 * b * (2 * d')) + 2 * c * (2 * a') + 2 * d * (2 * b')
        = 2 * (2 * (a * c' + -(b * d') + c * a' + d * b')) by ring, half_of_four]; ring
  · rw [show 2 * a * (2 * d') + 2 * b * (2 * c') + -(2 * c * (2 * b')) + 2 * d * (2 * a')
        = 2 * (2 * (a * d' + b * c' + -(c * b') + d * a')) by ring, half_of_four]; ring

/-- **F — doubling carries the depth-2 positions to the units' positions.** -/
theorem double_posH : ∀ n : Fin 3, double (posH n) = pos n := by decide

/-- **F — doubling carries the eight signed depth-2 addresses onto the Lipschitz units.** -/
theorem double_signed_addresses_are_the_lipschitz_units :
    (∀ p : Bool × Bool, double (addrOf p) ∈ lipschitz ∧ double (-(addrOf p)) ∈ lipschitz) ∧
    (∀ z ∈ lipschitz, ∃ p : Bool × Bool, double (addrOf p) = z ∨ double (-(addrOf p)) = z) := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the positions, the aspects and the cosets are one three.**

(i) `hopfCard 2` is the number of units, `2³ · base`; `base` divides it exactly once and is its only
odd prime divisor; the aspect takes `base` values, the number of non-null depth-2 addresses.
(ii) Units share a shift exactly when they share a coset of the Lipschitz units; each coset has
eight units and meets the complement once; conjugation carries `iU` to the position the shift names,
equivariantly in the unit.
(iii) The product-preserving permutations of the depth-2 positions are exactly the three
translations; conjugation by a unit is the translation by its shift, a composition-respecting map
that is the identity exactly on the Lipschitz units.
(iv) Doubling the coordinates carries the depth-2 product to the units' product and the depth-2
positions to the units' positions. -/
theorem the_positions_the_aspects_and_the_cosets_are_one_three :
    (hopfCard 2 = units.length ∧ hopfCard 2 = 2 ^ 3 * base ∧ ¬ base ^ 2 ∣ hopfCard 2 ∧
      (∀ p : ℕ, p.Prime → Odd p → p ∣ hopfCard 2 → p = base)) ∧
    ((units.map aspect).dedup.length = base ∧ base = hopfStem 2) ∧
    (∀ q ∈ units, ∀ r ∈ units, shift q = shift r ↔ mul (conj r) q ∈ lipschitz) ∧
    ((∀ s : Fin 3, ∃ n : Fin 3, shift (omegaPow n) = s) ∧
      (∀ m n : Fin 3, shift (omegaPow m) = shift (omegaPow n) → m = n)) ∧
    (∀ q ∈ units, conjAct q iU = pos (shift q) ∨ conjAct q iU = mul negOne (pos (shift q))) ∧
    (∀ g ∈ units, ∀ q ∈ units,
      shift (mul g q) = shift g + shift q ∧
      (conjAct g (pos (shift q)) = pos (shift (mul g q)) ∨
        conjAct g (pos (shift q)) = mul negOne (pos (shift (mul g q))))) ∧
    (∀ σ : Equiv.Perm (Fin 3),
      (∀ x y : HH, permH σ (x * y) = permH σ x * permH σ y) ↔ ∃ s : Fin 3, σ = transl s) ∧
    (∀ q ∈ units, ∀ n : Fin 3,
      conjAct q (pos n) = pos (transl (shift q) n) ∨
        conjAct q (pos n) = mul negOne (pos (transl (shift q) n))) ∧
    (∀ q ∈ units, transl (shift q) = 1 ↔ q ∈ lipschitz) ∧
    (∀ x y : HH, double (x * y) = mul (double x) (double y)) ∧
    (∀ n : Fin 3, double (posH n) = pos n) :=
  ⟨⟨hopfCard_two_is_the_unit_count, the_odd_part_of_hopfCard_two_is_base.1,
    the_odd_part_of_hopfCard_two_is_base.2.2.1, the_odd_part_of_hopfCard_two_is_base.2.2.2.1⟩,
   ⟨the_aspect_count_is_the_position_count.1, the_aspect_count_is_the_position_count.2.1⟩,
   same_shift_iff_same_coset, the_complement_meets_each_coset_once.2,
   a_unit_carries_i_to_its_shift, the_correspondence_is_equivariant,
   product_preserving_iff_translation,
   fun q hq n => (conjugation_is_the_translation_by_the_shift q hq n).1,
   the_rotation_of_a_unit.2, double_mul, double_posH⟩

/-! ## Axiom footprint -/

#print axioms hopfCard_two_is_the_unit_count
#print axioms the_odd_part_of_hopfCard_two_is_base
#print axioms the_aspect_count_is_the_position_count
#print axioms same_shift_iff_same_coset
#print axioms shift_zero_iff_lipschitz
#print axioms the_complement_meets_each_coset_once
#print axioms a_unit_carries_i_to_its_shift
#print axioms the_correspondence_is_equivariant
#print axioms cyc_is_transl_one
#print axioms product_preserving_iff_translation
#print axioms translation_unique
#print axioms conjugation_is_the_translation_by_the_shift
#print axioms the_rotation_of_a_unit
#print axioms double_mul
#print axioms double_posH
#print axioms double_signed_addresses_are_the_lipschitz_units
#print axioms the_positions_the_aspects_and_the_cosets_are_one_three

end RET.Convergence.ThePositionsTheAspectsAndTheCosetsAreOneThree
