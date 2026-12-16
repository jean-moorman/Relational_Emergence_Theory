/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRungRotationAndTheStepRotationMeetOnlyAtTheSeam — at depth 3 there are two product-preserving
  rotations of order three: the rotation of the depth-2 positions doubled, which keeps the rung and
  fixes `ℓ` but changes weights, and the rotation of the three doubling steps, which keeps every weight
  and fixes the weight-three address but leaves the rung; an order-three permutation of the addresses
  keeping both triples moves none of their members

## §1 — the rung rotation

`rungRot` applies the product-preserving rotation `permH cyc` of the depth-2 positions
(`TheAspectRotatesTheThreePositions`) to both halves of a depth-3 element. It preserves every product
(`rungRot_mul`), has order three (`rungRot_cubed`), and on the old half is `permH cyc` itself
(`rungRot_on_the_old_half`). It carries `e1 ↦ e2 ↦ e1·e2 ↦ e1` and fixes `eL`
(`rungRot_on_the_lower_triple`); among the seven non-null basis addresses it fixes `eL` alone
(`rungRot_fixes_only_eL`). It keeps the rung — the depth-3 bit of every address
(`rungRot_keeps_the_rung`) — and changes weights: it carries the weight-one `e2` to the weight-two
`e1·e2` (`rungRot_changes_a_weight`).

## §2 — the step rotation

`stepRot` is the signed permutation of the eight depth-3 coordinates carrying the three steps
`e1 ↦ e2 ↦ eL ↦ e1` (`stepRot_on_the_upper_triple`). It preserves every product (`stepRot_mul`) and
has order three (`stepRot_cubed`). On addresses it is the cyclic shift of the three bits, up to sign
(`stepRot_shifts_the_bits`), so it keeps every weight (`stepRot_keeps_the_weight`); among the seven
non-null basis addresses it fixes the weight-three address alone (`stepRot_fixes_only_the_break`). It
does not keep the rung: it carries the weight-two `e1·e2` out of the depth-2 carrier
(`stepRot_leaves_the_rung`). Both rotations carry the associator of the three steps to the associator
of the images (`both_rotations_carry_the_break`).

## §3 — no rotation keeps both triples

The lower triple `{i, j, ij}` and the upper triple `{i, j, ℓ}`
(`TrinaryIsTheDepthTwoBitAddress.lowerTriple`, `upperTriple`) share two members and differ at the
seam. A permutation of the depth-3 addresses mapping both onto themselves fixes both seam members
(`keeping_both_fixes_the_seam`); if it also has order three it fixes every member of both
(`an_order_three_permutation_keeping_both_moves_none`). So the rung rotation, which cycles the lower
triple, and the step rotation, which cycles the upper, are not one rotation of the addresses.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAspectRotatesTheThreePositions
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheRungRotationAndTheStepRotationMeetOnlyAtTheSeam

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress
  (addr3 wt lowerTriple upperTriple the_two_triples_differ_at_one)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH conj_CD conj_CDCD conjZ)
open RET.Convergence.TheAspectRotatesTheThreePositions (permH cyc coordH)

/-- The shipped associator `(xy)z − x(yz)` on the depth-3 level. -/
abbrev assoc3 (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-! ## §1 — the rung rotation -/

/-- **F — the product-preserving rotation of the depth-2 positions, written out**: it moves the
`iH`, `jH`, `kH` coordinates to `jH`, `kH`, `iH`. -/
theorem permH_cyc_explicit (x : HH) :
    permH cyc x = ⟨⟨x.re.re, x.im.im⟩, ⟨x.re.im, x.im.re⟩⟩ := by
  rw [RET.Convergence.TheAspectRotatesTheThreePositions.permH_explicit cyc 2 0 1
    (by decide) (by decide) (by decide)]
  simp [coordH]

/-- The **rung rotation**: the positions' rotation applied to both halves of a depth-3 element. -/
def rungRot (x : OO) : OO := ⟨permH cyc x.re, permH cyc x.im⟩

theorem rungRot_explicit (x : OO) :
    rungRot x = ⟨⟨⟨x.re.re.re, x.re.im.im⟩, ⟨x.re.re.im, x.re.im.re⟩⟩,
      ⟨⟨x.im.re.re, x.im.im.im⟩, ⟨x.im.re.im, x.im.im.re⟩⟩⟩ := by
  simp only [rungRot, permH_cyc_explicit]

/-- **F — THE RUNG ROTATION PRESERVES EVERY PRODUCT.** -/
theorem rungRot_mul (x y : OO) : rungRot (x * y) = rungRot x * rungRot y := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := y
  simp only [rungRot_explicit]
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [re_mul, im_mul, conj_CDCD, conj_CD, conjZ, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

/-- **F — it has order three.** -/
theorem rungRot_cubed (x : OO) : rungRot (rungRot (rungRot x)) = x := by
  simp only [rungRot_explicit]

/-- **F — on the old half it is the positions' rotation.** -/
theorem rungRot_on_the_old_half (h : HH) : rungRot ⟨h, 0⟩ = ⟨permH cyc h, 0⟩ := by
  simp only [rungRot]
  congr 1

/-- **F — it cycles the lower triple and fixes `eL`.** -/
theorem rungRot_on_the_lower_triple :
    rungRot e1 = e2 ∧ rungRot e2 = e1 * e2 ∧ rungRot (e1 * e2) = e1 ∧ rungRot eL = eL := by
  simp only [rungRot_explicit]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — among the non-null basis addresses it fixes `eL` alone.** -/
theorem rungRot_fixes_only_eL :
    ∀ b2 b1 b0 : Bool, (b2, b1, b0) ≠ (false, false, false) →
      (rungRot (addr3 b2 b1 b0) = addr3 b2 b1 b0 ↔ (b2, b1, b0) = (true, false, false)) := by
  simp only [rungRot_explicit]
  decide

/-- **F — it keeps the rung**: every basis address goes, up to sign, to one with the same depth-3
bit. -/
theorem rungRot_keeps_the_rung :
    ∀ b2 b1 b0 : Bool, ∃ c1 c0 : Bool,
      rungRot (addr3 b2 b1 b0) = addr3 b2 c1 c0 ∨ rungRot (addr3 b2 b1 b0) = -(addr3 b2 c1 c0) := by
  simp only [rungRot_explicit]
  decide

/-- **F — and it changes a weight**: the weight-one `e2` goes to the weight-two `e1·e2`. -/
theorem rungRot_changes_a_weight :
    rungRot (addr3 false true false) = addr3 false true true ∧
    wt (false, true, false) = 1 ∧ wt (false, true, true) = 2 := by
  simp only [rungRot_explicit]
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §2 — the step rotation -/

/-- The **step rotation**: the signed permutation of the depth-3 coordinates carrying
`e1 ↦ e2 ↦ eL ↦ e1`. -/
def stepRot (x : OO) : OO :=
  ⟨⟨⟨x.re.re.re, x.im.re.re⟩, ⟨x.re.re.im, -x.im.re.im⟩⟩,
   ⟨⟨x.re.im.re, -x.im.im.re⟩, ⟨x.re.im.im, x.im.im.im⟩⟩⟩

/-- **F — THE STEP ROTATION PRESERVES EVERY PRODUCT.** -/
theorem stepRot_mul (x y : OO) : stepRot (x * y) = stepRot x * stepRot y := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := y
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [stepRot, re_mul, im_mul, conj_CDCD, conj_CD, conjZ, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> ring

/-- **F — it has order three.** -/
theorem stepRot_cubed (x : OO) : stepRot (stepRot (stepRot x)) = x := by
  simp only [stepRot, neg_neg]

/-- **F — it cycles the three steps.** -/
theorem stepRot_on_the_upper_triple : stepRot e1 = e2 ∧ stepRot e2 = eL ∧ stepRot eL = e1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — on addresses it is the cyclic shift of the three bits, up to sign.** -/
theorem stepRot_shifts_the_bits :
    ∀ b2 b1 b0 : Bool,
      stepRot (addr3 b2 b1 b0) = addr3 b1 b0 b2 ∨ stepRot (addr3 b2 b1 b0) = -(addr3 b1 b0 b2) := by
  decide

/-- **F — so it keeps every weight.** -/
theorem stepRot_keeps_the_weight : ∀ b2 b1 b0 : Bool, wt (b1, b0, b2) = wt (b2, b1, b0) := by
  decide

/-- **F — among the non-null basis addresses it fixes the weight-three address alone.** -/
theorem stepRot_fixes_only_the_break :
    ∀ b2 b1 b0 : Bool, (b2, b1, b0) ≠ (false, false, false) →
      (stepRot (addr3 b2 b1 b0) = addr3 b2 b1 b0 ↔ (b2, b1, b0) = (true, true, true)) := by
  decide

/-- **F — and the weight-three address is the product of the three steps.** -/
theorem the_break_address_is_the_product_of_the_steps : (e1 * e2) * eL = addr3 true true true := by
  decide

/-- **F — it does not keep the rung**: the weight-two `e1·e2` of the depth-2 carrier goes to an
address with the depth-3 bit set. -/
theorem stepRot_leaves_the_rung :
    stepRot (addr3 false true true) = addr3 true true false ∧
    addr3 false true true = e1 * e2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **F — both rotations carry the associator of the three steps to the associator of the
images.** -/
theorem both_rotations_carry_the_break :
    rungRot (assoc3 e1 e2 eL) = assoc3 (rungRot e1) (rungRot e2) (rungRot eL) ∧
    stepRot (assoc3 e1 e2 eL) = assoc3 (stepRot e1) (stepRot e2) (stepRot eL) ∧
    assoc3 e1 e2 eL ≠ 0 := by
  simp only [rungRot_explicit]
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §3 — no rotation keeps both triples -/

/-- **F — a permutation of the addresses keeping both triples fixes both seam members.** -/
theorem keeping_both_fixes_the_seam (σ : Equiv.Perm (Bool × Bool × Bool))
    (hl : lowerTriple.map σ.toEmbedding = lowerTriple)
    (hu : upperTriple.map σ.toEmbedding = upperTriple) :
    σ (false, true, true) = (false, true, true) ∧ σ (true, false, false) = (true, false, false) := by
  have hlu : (lowerTriple \ upperTriple).map σ.toEmbedding = lowerTriple \ upperTriple := by
    rw [Finset.map_sdiff, hl, hu]
  have hul : (upperTriple \ lowerTriple).map σ.toEmbedding = upperTriple \ lowerTriple := by
    rw [Finset.map_sdiff, hl, hu]
  obtain ⟨_, h1, h2⟩ := the_two_triples_differ_at_one
  rw [h1] at hlu
  rw [h2] at hul
  refine ⟨?_, ?_⟩
  · have hm : σ.toEmbedding (false, true, true) ∈
        ({(false, true, true)} : Finset (Bool × Bool × Bool)).map σ.toEmbedding :=
      Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)
    rw [hlu, Finset.mem_singleton] at hm
    exact hm
  · have hm : σ.toEmbedding (true, false, false) ∈
        ({(true, false, false)} : Finset (Bool × Bool × Bool)).map σ.toEmbedding :=
      Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)
    rw [hul, Finset.mem_singleton] at hm
    exact hm

/-- **F — AN ORDER-THREE PERMUTATION OF THE ADDRESSES KEEPING BOTH TRIPLES MOVES NONE OF THEIR
MEMBERS.** -/
theorem an_order_three_permutation_keeping_both_moves_none (σ : Equiv.Perm (Bool × Bool × Bool))
    (hl : lowerTriple.map σ.toEmbedding = lowerTriple)
    (hu : upperTriple.map σ.toEmbedding = upperTriple)
    (h3 : ∀ x, σ (σ (σ x)) = x) :
    ∀ x ∈ lowerTriple ∪ upperTriple, σ x = x := by
  obtain ⟨hs1, hs2⟩ := keeping_both_fixes_the_seam σ hl hu
  have hi : (lowerTriple ∩ upperTriple).map σ.toEmbedding = lowerTriple ∩ upperTriple := by
    rw [Finset.map_inter, hl, hu]
  have hshared : lowerTriple ∩ upperTriple = {(false, false, true), (false, true, false)} := by
    decide
  rw [hshared] at hi
  have hmem : ∀ y ∈ ({(false, false, true), (false, true, false)} : Finset (Bool × Bool × Bool)),
      σ y = (false, false, true) ∨ σ y = (false, true, false) := by
    intro y hy
    have hm : σ.toEmbedding y ∈
        ({(false, false, true), (false, true, false)} : Finset (Bool × Bool × Bool)).map
          σ.toEmbedding := Finset.mem_map_of_mem _ hy
    rw [hi] at hm
    simpa using hm
  have ha := hmem (false, false, true) (by decide)
  have hb := hmem (false, true, false) (by decide)
  have hfa : σ (false, false, true) = (false, false, true) := by
    rcases ha with ha | ha
    · exact ha
    · exfalso
      rcases hb with hb | hb
      · have := h3 (false, false, true)
        rw [ha, hb, ha] at this
        exact absurd this (by decide)
      · have := σ.injective (ha.trans hb.symm)
        exact absurd this (by decide)
  have hfb : σ (false, true, false) = (false, true, false) := by
    rcases hb with hb | hb
    · exact absurd (σ.injective (hb.trans hfa.symm)) (by decide)
    · exact hb
  intro x hx
  have hx' : x = (false, false, true) ∨ x = (false, true, false) ∨ x = (false, true, true) ∨
      x = (true, false, false) := by
    revert x; decide
  rcases hx' with rfl | rfl | rfl | rfl
  · exact hfa
  · exact hfb
  · exact hs1
  · exact hs2

/-! ## §4 — capstone -/

/-- **F (capstone) — the rung rotation and the step rotation meet only at the seam.**

(i) The positions' rotation applied to both halves preserves every depth-3 product, has order three,
is the positions' rotation on the old half, cycles `e1, e2, e1·e2`, fixes `eL` and no other non-null
basis address, keeps every address's depth-3 bit, and carries the weight-one `e2` to the weight-two
`e1·e2`.
(ii) The step rotation preserves every depth-3 product, has order three, cycles `e1, e2, eL`, shifts
the three address bits up to sign so keeps every weight, fixes the weight-three address `(e1·e2)·eL`
and no other non-null basis address, and carries `e1·e2` to an address with the depth-3 bit set.
(iii) Both carry the associator of the steps to the associator of the images.
(iv) An order-three permutation of the addresses keeping both triples moves none of their
members. -/
theorem the_rung_rotation_and_the_step_rotation_meet_only_at_the_seam :
    (∀ x y : OO, rungRot (x * y) = rungRot x * rungRot y) ∧
    (∀ x : OO, rungRot (rungRot (rungRot x)) = x) ∧
    (∀ h : HH, rungRot ⟨h, 0⟩ = ⟨permH cyc h, 0⟩) ∧
    (rungRot e1 = e2 ∧ rungRot e2 = e1 * e2 ∧ rungRot (e1 * e2) = e1 ∧ rungRot eL = eL) ∧
    (∀ b2 b1 b0 : Bool, (b2, b1, b0) ≠ (false, false, false) →
      (rungRot (addr3 b2 b1 b0) = addr3 b2 b1 b0 ↔ (b2, b1, b0) = (true, false, false))) ∧
    (∀ b2 b1 b0 : Bool, ∃ c1 c0 : Bool,
      rungRot (addr3 b2 b1 b0) = addr3 b2 c1 c0 ∨ rungRot (addr3 b2 b1 b0) = -(addr3 b2 c1 c0)) ∧
    (∀ x y : OO, stepRot (x * y) = stepRot x * stepRot y) ∧
    (∀ x : OO, stepRot (stepRot (stepRot x)) = x) ∧
    (stepRot e1 = e2 ∧ stepRot e2 = eL ∧ stepRot eL = e1) ∧
    (∀ b2 b1 b0 : Bool,
      stepRot (addr3 b2 b1 b0) = addr3 b1 b0 b2 ∨ stepRot (addr3 b2 b1 b0) = -(addr3 b1 b0 b2)) ∧
    (∀ b2 b1 b0 : Bool, (b2, b1, b0) ≠ (false, false, false) →
      (stepRot (addr3 b2 b1 b0) = addr3 b2 b1 b0 ↔ (b2, b1, b0) = (true, true, true))) ∧
    (stepRot (e1 * e2) = addr3 true true false) ∧
    (∀ σ : Equiv.Perm (Bool × Bool × Bool),
      lowerTriple.map σ.toEmbedding = lowerTriple → upperTriple.map σ.toEmbedding = upperTriple →
      (∀ x, σ (σ (σ x)) = x) → ∀ x ∈ lowerTriple ∪ upperTriple, σ x = x) :=
  ⟨rungRot_mul, rungRot_cubed, rungRot_on_the_old_half, rungRot_on_the_lower_triple,
   rungRot_fixes_only_eL, rungRot_keeps_the_rung, stepRot_mul, stepRot_cubed,
   stepRot_on_the_upper_triple, stepRot_shifts_the_bits, stepRot_fixes_only_the_break,
   by rw [← stepRot_leaves_the_rung.2]; exact stepRot_leaves_the_rung.1,
   an_order_three_permutation_keeping_both_moves_none⟩

/-! ## Axiom footprint -/

#print axioms permH_cyc_explicit
#print axioms rungRot_mul
#print axioms rungRot_cubed
#print axioms rungRot_on_the_old_half
#print axioms rungRot_on_the_lower_triple
#print axioms rungRot_fixes_only_eL
#print axioms rungRot_keeps_the_rung
#print axioms rungRot_changes_a_weight
#print axioms stepRot_mul
#print axioms stepRot_cubed
#print axioms stepRot_on_the_upper_triple
#print axioms stepRot_shifts_the_bits
#print axioms stepRot_keeps_the_weight
#print axioms stepRot_fixes_only_the_break
#print axioms the_break_address_is_the_product_of_the_steps
#print axioms stepRot_leaves_the_rung
#print axioms both_rotations_carry_the_break
#print axioms keeping_both_fixes_the_seam
#print axioms an_order_three_permutation_keeping_both_moves_none
#print axioms the_rung_rotation_and_the_step_rotation_meet_only_at_the_seam

end RET.Convergence.TheRungRotationAndTheStepRotationMeetOnlyAtTheSeam
