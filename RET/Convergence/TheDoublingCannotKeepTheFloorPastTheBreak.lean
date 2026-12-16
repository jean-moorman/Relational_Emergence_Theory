/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingCannotKeepTheFloorPastTheBreak — on the sedenions `SS = CD OO`, no product meets the
  demands of the doubling and both pairwise floors: the floor's defect there is the old level's
  associator, the depth-3 break

## §1 — coordinates on the sedenions

`coS`, `ofCoS` are the sixteen coordinates of `SS = CD OO`; `oneOO = ⟨oneHH, 0⟩` is the unit of
`OO`; `cdT16` is the table of the doubling product on `SS`.

## §2 — the products forced by the demands and the floors

For a product on `SS` meeting `TheDoublingProductIsForced.Demands oneOO` (additive, unital, the old
half multiplying as `OO`, the new half the copy, the new unit squaring to the half-turn, crossing
the new unit reversing what crosses) and both floors, the demands fix the basis products `eᵢeⱼ`
with `i = 0`, `j = 0`, `i, j < 8`, `j = 8`, `i = 8 > j` or `i = j = 8` (`SSTable.Table16`). Sixteen
further basis products — `e₂e₁₀`, `e₈e₉`, `e₈e₁₀`, `e₈e₁₁`, `e₁e₁₀`, `e₂e₉`, `e₄e₁₀`, `e₄e₁₁`,
`e₅e₁₀`, `e₆e₉`, `e₁₀e₈`, `e₁₄e₈`, `e₁₀e₁₀`, `e₁₄e₁₀`, `e₁₀e₁`, `e₁₄e₁` — are each fixed by one
instance of a floor at `x = eₚ + e_q`, `y = eᵣ` (with `SSTable.inv_left`, `SSTable.inv_right` where
the instance fixes a product multiplied by a unit squaring to `−e₀`). With these, the two sides of
the right floor at `x = e₁ + e₁₀`, `y = e₄` read `−2e₄ − 2e₁₅` and `−2e₄` (`SSTable.forced_lhs`,
`SSTable.forced_rhs`).

## §3 — the floor instance is the break

`e₁ + e₁₀ = ⟨e₁, e₂⟩` and `e₄ = ⟨eL, 0⟩`, the break's triple, and `⟨0, associator e₁ e₂ eL⟩` has
coordinates `2e₁₅`. Hence **`the_floor_defect_is_the_old_associator`**: for a product on `SS`
meeting the demands and both floors,
`(y·x)·x − y·(x·x) = −⟨0, associator e₁ e₂ eL⟩` at `x = ⟨e₁, e₂⟩`, `y = ⟨eL, 0⟩`. The right floor
makes the left side `0`, so **`the_kept_floor_forces_the_old_level_to_associate`**:
`associator e₁ e₂ eL = 0`, against `associator_e1_e2_eL_ne_zero`:
**`the_floor_cannot_be_kept_past_the_break`**.

## §4 — the norm route reaches the same wall

With `rcS`, `ambS` the real coordinate and ambient line of `SS`, the norm demands of
`TheDoublingProductIsForcedByItsNormReading` on `SS` pin the sum of squares — 91 instances of the
reading whose four products are fixed by the demands give `SSNorm.S_all` — so they give that
module's `Setting` (`setting_SS`), hence the half-turn, the reversal-crossing
(`norm_forces_half_turn_SS`, `norm_forces_reversal_SS`) and both floors:
**`no_norm_reading_past_the_break`**.

## §5 — capstone

`the_doubling_cannot_keep_the_floor_past_the_break` assembles §3 and §4.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDoublingProductIsForced
import RET.Convergence.TheDoublingProductIsForcedByItsNormReading

set_option linter.unusedVariables false

namespace RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero e1 e2 eL
   associator_e1_e2_eL_ne_zero)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  renaming associator → octAssociator
open RET.Convergence.TheDoublingProductIsForced

/-- The sedenion carrier `SS = CD OO`. -/
abbrev SS := CD OO

/-- The unit of the octonion rung, `⟨oneHH, 0⟩ : OO`. -/
def oneOO : OO := ⟨oneHH, 0⟩

theorem oneOO_mul (a : OO) : oneOO * a = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneOO, oneHH_mul, mul_oneHH]

theorem mul_oneOO (a : OO) : a * oneOO = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneOO, mul_oneHH, conj_oneHH, StarConj.conj_zero]

theorem conj_oneOO : conj oneOO = oneOO := by decide

/-! ## §1 — coordinates on the sedenions -/

/-- Coordinates on `SS`. -/
def coS : SS →+ (Fin 16 → ℤ) where
  toFun x := ![x.re.re.re.re, x.re.re.re.im, x.re.re.im.re, x.re.re.im.im, x.re.im.re.re,
      x.re.im.re.im, x.re.im.im.re, x.re.im.im.im, x.im.re.re.re, x.im.re.re.im, x.im.re.im.re,
      x.im.re.im.im, x.im.im.re.re, x.im.im.re.im, x.im.im.im.re, x.im.im.im.im]
  map_zero' := by funext k; fin_cases k <;> rfl
  map_add' x y := by funext k; fin_cases k <;> rfl

/-- The element of `SS` with given coordinates. -/
def ofCoS : (Fin 16 → ℤ) →+ SS where
  toFun v := ⟨⟨⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩, ⟨⟨v 4, v 5⟩, ⟨v 6, v 7⟩⟩⟩, ⟨⟨⟨v 8, v 9⟩, ⟨v 10, v 11⟩⟩,
      ⟨⟨v 12, v 13⟩, ⟨v 14, v 15⟩⟩⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofCoS_coS (x : SS) : ofCoS (coS x) = x := rfl

theorem coS_ofCoS (v : Fin 16 → ℤ) : coS (ofCoS v) = v := by
  funext k; fin_cases k <;> rfl

/-- The table of the doubling product on `SS`. -/
def cdT16 (i j : Fin 16) : Fin 16 → ℤ := coS (ofCoS (E i) * ofCoS (E j))

/-! ## §2 — the products forced by the demands and the floors -/

namespace SSTable

/-- What the demands and the two floors say about a table on `Fin 16`. -/
structure Table16 (T : Fin 16 → Fin 16 → Fin 16 → ℤ) : Prop where
  left : ∀ u v, tm T (tm T u u) v = tm T u (tm T u v)
  right : ∀ u v, tm T (tm T v u) u = tm T v (tm T u u)
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 16, i.val < 8 → j.val < 8 → T i j = cdT16 i j
  copy : ∀ i : Fin 16, i.val < 8 → T i 8 = cdT16 i 8
  rev : ∀ j : Fin 16, j.val < 8 → T 8 j = cdT16 8 j
  half : T 8 8 = cdT16 8 8

variable {T : Fin 16 → Fin 16 → Fin 16 → ℤ}

theorem inv_left (h : Table16 T) {a : Fin 16} (ha : T a a = -E 0) (w : Fin 16 → ℤ) :
    tm T (E a) (tm T (E a) w) = -w := by
  rw [← h.left (E a) w, tm_E_E, ha, tm_neg_left, tm_unit_left T 0 h.row0]

theorem inv_right (h : Table16 T) {a : Fin 16} (ha : T a a = -E 0) (w : Fin 16 → ℤ) :
    tm T (tm T w (E a)) (E a) = -w := by
  rw [h.right (E a) w, tm_E_E, ha, tm_neg_right, tm_unit_right T 0 h.col0]

theorem p_1_1 (h : Table16 T) : T 1 1 = -E 0 :=
  (h.old 1 1 (by decide) (by decide)).trans (by decide)

theorem p_1_2 (h : Table16 T) : T 1 2 = E 3 :=
  (h.old 1 2 (by decide) (by decide)).trans (by decide)

theorem p_1_3 (h : Table16 T) : T 1 3 = -E 2 :=
  (h.old 1 3 (by decide) (by decide)).trans (by decide)

theorem p_1_8 (h : Table16 T) : T 1 8 = E 9 :=
  (h.copy 1 (by decide)).trans (by decide)

theorem p_2_1 (h : Table16 T) : T 2 1 = -E 3 :=
  (h.old 2 1 (by decide) (by decide)).trans (by decide)

theorem p_2_2 (h : Table16 T) : T 2 2 = -E 0 :=
  (h.old 2 2 (by decide) (by decide)).trans (by decide)

theorem p_2_3 (h : Table16 T) : T 2 3 = E 1 :=
  (h.old 2 3 (by decide) (by decide)).trans (by decide)

theorem p_2_8 (h : Table16 T) : T 2 8 = E 10 :=
  (h.copy 2 (by decide)).trans (by decide)

theorem p_3_1 (h : Table16 T) : T 3 1 = E 2 :=
  (h.old 3 1 (by decide) (by decide)).trans (by decide)

theorem p_3_8 (h : Table16 T) : T 3 8 = E 11 :=
  (h.copy 3 (by decide)).trans (by decide)

theorem p_4_1 (h : Table16 T) : T 4 1 = -E 5 :=
  (h.old 4 1 (by decide) (by decide)).trans (by decide)

theorem p_4_2 (h : Table16 T) : T 4 2 = -E 6 :=
  (h.old 4 2 (by decide) (by decide)).trans (by decide)

theorem p_4_3 (h : Table16 T) : T 4 3 = -E 7 :=
  (h.old 4 3 (by decide) (by decide)).trans (by decide)

theorem p_4_4 (h : Table16 T) : T 4 4 = -E 0 :=
  (h.old 4 4 (by decide) (by decide)).trans (by decide)

theorem p_4_6 (h : Table16 T) : T 4 6 = E 2 :=
  (h.old 4 6 (by decide) (by decide)).trans (by decide)

theorem p_4_7 (h : Table16 T) : T 4 7 = E 3 :=
  (h.old 4 7 (by decide) (by decide)).trans (by decide)

theorem p_4_8 (h : Table16 T) : T 4 8 = E 12 :=
  (h.copy 4 (by decide)).trans (by decide)

theorem p_5_1 (h : Table16 T) : T 5 1 = E 4 :=
  (h.old 5 1 (by decide) (by decide)).trans (by decide)

theorem p_5_2 (h : Table16 T) : T 5 2 = -E 7 :=
  (h.old 5 2 (by decide) (by decide)).trans (by decide)

theorem p_5_5 (h : Table16 T) : T 5 5 = -E 0 :=
  (h.old 5 5 (by decide) (by decide)).trans (by decide)

theorem p_5_7 (h : Table16 T) : T 5 7 = E 2 :=
  (h.old 5 7 (by decide) (by decide)).trans (by decide)

theorem p_5_8 (h : Table16 T) : T 5 8 = E 13 :=
  (h.copy 5 (by decide)).trans (by decide)

theorem p_6_1 (h : Table16 T) : T 6 1 = E 7 :=
  (h.old 6 1 (by decide) (by decide)).trans (by decide)

theorem p_6_6 (h : Table16 T) : T 6 6 = -E 0 :=
  (h.old 6 6 (by decide) (by decide)).trans (by decide)

theorem p_6_7 (h : Table16 T) : T 6 7 = -E 1 :=
  (h.old 6 7 (by decide) (by decide)).trans (by decide)

theorem p_6_8 (h : Table16 T) : T 6 8 = E 14 :=
  (h.copy 6 (by decide)).trans (by decide)

theorem p_7_1 (h : Table16 T) : T 7 1 = -E 6 :=
  (h.old 7 1 (by decide) (by decide)).trans (by decide)

theorem p_7_8 (h : Table16 T) : T 7 8 = E 15 :=
  (h.copy 7 (by decide)).trans (by decide)

theorem p_8_1 (h : Table16 T) : T 8 1 = -E 9 :=
  (h.rev 1 (by decide)).trans (by decide)

theorem p_8_2 (h : Table16 T) : T 8 2 = -E 10 :=
  (h.rev 2 (by decide)).trans (by decide)

theorem p_8_3 (h : Table16 T) : T 8 3 = -E 11 :=
  (h.rev 3 (by decide)).trans (by decide)

theorem p_8_4 (h : Table16 T) : T 8 4 = -E 12 :=
  (h.rev 4 (by decide)).trans (by decide)

theorem p_8_5 (h : Table16 T) : T 8 5 = -E 13 :=
  (h.rev 5 (by decide)).trans (by decide)

theorem p_8_6 (h : Table16 T) : T 8 6 = -E 14 :=
  (h.rev 6 (by decide)).trans (by decide)

theorem p_8_7 (h : Table16 T) : T 8 7 = -E 15 :=
  (h.rev 7 (by decide)).trans (by decide)

theorem p_8_8 (h : Table16 T) : T 8 8 = -E 0 :=
  h.half.trans (by decide)

theorem p_2_10 (h : Table16 T) : T 2 10 = -E 8 := by
  have I := h.left (E 0 + E 2) (E 8)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_8 h] at I
  linear_combination (-1 : Fin 16 → ℤ) * I

theorem p_8_9 (h : Table16 T) : T 8 9 = E 1 := by
  have I := h.left (E 0 + E 8) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_8_1 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_8_10 (h : Table16 T) : T 8 10 = E 2 := by
  have I := h.left (E 0 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_8_2 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_8_11 (h : Table16 T) : T 8 11 = E 3 := by
  have I := h.left (E 0 + E 8) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_8_3 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_1_10 (h : Table16 T) : T 1 10 = -E 11 := by
  have I := h.left (E 1 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_1_1 h,
      p_1_2 h, p_1_3 h, p_1_8 h, p_8_1 h, p_8_10 h, p_8_2 h, p_8_3 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_2_9 (h : Table16 T) : T 2 9 = E 11 := by
  have I := h.left (E 2 + E 8) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_2_1 h,
      p_2_2 h, p_2_3 h, p_2_8 h, p_8_1 h, p_8_2 h, p_8_3 h, p_8_8 h, p_8_9 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_4_10 (h : Table16 T) : T 4 10 = E 14 := by
  have I := h.left (E 4 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_4_2 h,
      p_4_4 h, p_4_6 h, p_4_8 h, p_8_10 h, p_8_2 h, p_8_4 h, p_8_6 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_4_11 (h : Table16 T) : T 4 11 = E 15 := by
  have I := h.left (E 4 + E 8) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_4_3 h,
      p_4_4 h, p_4_7 h, p_4_8 h, p_8_11 h, p_8_3 h, p_8_4 h, p_8_7 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_5_10 (h : Table16 T) : T 5 10 = E 15 := by
  have I := h.left (E 5 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_5_2 h,
      p_5_5 h, p_5_7 h, p_5_8 h, p_8_10 h, p_8_2 h, p_8_5 h, p_8_7 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_6_9 (h : Table16 T) : T 6 9 = -E 15 := by
  have I := h.left (E 6 + E 8) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_6_1 h,
      p_6_6 h, p_6_7 h, p_6_8 h, p_8_1 h, p_8_6 h, p_8_7 h, p_8_8 h, p_8_9 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_10_8 (h : Table16 T) : T 10 8 = -E 2 := by
  have I := h.right (E 0 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_2_8 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_14_8 (h : Table16 T) : T 14 8 = -E 6 := by
  have I := h.right (E 0 + E 8) (E 6)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_6_8 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_10_10 (h : Table16 T) : T 10 10 = -E 0 := by
  have I := h.right (E 0 + E 10) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_2_10 h,
      p_8_10 h] at I
  have J : tm T (E 2) (T 10 10) = -E 2 := by linear_combination (-1 : Fin 16 → ℤ) * I
  have K := inv_left h (p_2_2 h) (T 10 10)
  rw [J] at K
  simp only [tm_neg_right, tm_E_E, p_2_2 h] at K
  linear_combination K

theorem p_14_10 (h : Table16 T) : T 14 10 = -E 4 := by
  have I := h.right (E 0 + E 10) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_10_10 h,
      p_4_10 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_10_1 (h : Table16 T) : T 10 1 = E 11 := by
  have I := h.right (E 1 + E 8) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.col0, p_10_8 h,
      p_1_1 h, p_1_8 h, p_2_1 h, p_2_8 h, p_2_9 h, p_3_1 h, p_3_8 h, p_8_1 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

theorem p_14_1 (h : Table16 T) : T 14 1 = -E 15 := by
  have I := h.right (E 1 + E 8) (E 6)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.col0, p_14_8 h, p_1_1 h, p_1_8 h,
      p_6_1 h, p_6_8 h, p_6_9 h, p_7_1 h, p_7_8 h, p_8_1 h, p_8_8 h] at I
  linear_combination (1 : Fin 16 → ℤ) * I

/-- The left side of the right floor at `x = e₁ + e₁₀`, `y = e₄`, read with the forced products. -/
theorem forced_lhs (h : Table16 T) :
    tm T (tm T (E 4) (E 1 + E 10)) (E 1 + E 10) = -2 • E 4 - 2 • E 15 := by
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, p_14_1 h, p_14_10 h, p_4_1 h,
      p_4_10 h, p_5_1 h, p_5_10 h]
  ring

/-- The right side of the right floor at `x = e₁ + e₁₀`, `y = e₄`, read with the forced products. -/
theorem forced_rhs (h : Table16 T) :
    tm T (E 4) (tm T (E 1 + E 10) (E 1 + E 10)) = -2 • E 4 := by
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.col0, p_10_1 h, p_10_10 h,
      p_1_1 h, p_1_10 h, p_4_11 h]
  ring

end SSTable

/-! ## §3 — the floor instance is the break -/

/-- The table of a product on `SS`. -/
def tableOf16 (mul : SS → SS → SS) (i j : Fin 16) : Fin 16 → ℤ :=
  coS (mul (ofCoS (E i)) (ofCoS (E j)))

theorem eS_zero : ofCoS (E 0) = ⟨oneOO, 0⟩ := by decide

theorem eS_eight : ofCoS (E 8) = ⟨0, oneOO⟩ := by decide

theorem eS_lo (i : Fin 16) (hi : i.val < 8) : ofCoS (E i) = ⟨(ofCoS (E i)).re, 0⟩ := by
  fin_cases i <;> first | decide | exact absurd hi (by decide)

theorem table16_of {mul : SS → SS → SS} (hd : Demands oneOO mul) (hl : LeftFloor mul)
    (hr : RightFloor mul) : SSTable.Table16 (tableOf16 mul) := by
  have key : ∀ u v, tm (tableOf16 mul) u v = coS (mul (ofCoS u) (ofCoS v)) := by
    intro u v
    rw [expand coS ofCoS ofCoS_coS mul hd.add_left hd.add_right, coS_ofCoS, coS_ofCoS]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [key, ofCoS_coS]
    rw [hl]
  · intro u v
    simp only [key, ofCoS_coS]
    rw [hr]
  · intro j
    show coS (mul (ofCoS (E 0)) (ofCoS (E j))) = E j
    rw [eS_zero, hd.unit_left, coS_ofCoS]
  · intro i
    show coS (mul (ofCoS (E i)) (ofCoS (E 0))) = E i
    rw [eS_zero, hd.unit_right, coS_ofCoS]
  · intro i j hi hj
    show coS (mul (ofCoS (E i)) (ofCoS (E j))) = coS (ofCoS (E i) * ofCoS (E j))
    rw [eS_lo i hi, eS_lo j hj, hd.old_half, cd_old_half]
  · intro i hi
    show coS (mul (ofCoS (E i)) (ofCoS (E 8))) = coS (ofCoS (E i) * ofCoS (E 8))
    rw [eS_lo i hi, eS_eight, hd.copy, cd_copy oneOO oneOO_mul]
  · intro j hj
    show coS (mul (ofCoS (E 8)) (ofCoS (E j))) = coS (ofCoS (E 8) * ofCoS (E j))
    rw [eS_lo j hj, eS_eight, hd.reverses, cd_reverses oneOO oneOO_mul]
  · show coS (mul (ofCoS (E 8)) (ofCoS (E 8))) = coS (ofCoS (E 8) * ofCoS (E 8))
    rw [eS_eight, hd.half_turn, cd_half_turn oneOO oneOO_mul conj_oneOO]

theorem coS_x : coS (⟨e1, e2⟩ : SS) = E 1 + E 10 := by decide

theorem coS_y : coS (⟨eL, 0⟩ : SS) = E 4 := by decide

theorem coS_assoc : coS (⟨0, octAssociator e1 e2 eL⟩ : SS) = 2 • E 15 := by decide

/-- **F — THE FLOOR DEFECT IS THE OLD LEVEL'S ASSOCIATOR.** For a product on `SS` meeting the
demands and both floors, the right-floor defect at `x = ⟨e₁, e₂⟩`, `y = ⟨eL, 0⟩` — evaluated with
the basis products that the demands and the floors force — is `−⟨0, associator e₁ e₂ eL⟩`. -/
theorem the_floor_defect_is_the_old_associator (mul : SS → SS → SS) (hd : Demands oneOO mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) :
    mul (mul ⟨eL, 0⟩ ⟨e1, e2⟩) ⟨e1, e2⟩ - mul ⟨eL, 0⟩ (mul ⟨e1, e2⟩ ⟨e1, e2⟩) =
      -⟨0, octAssociator e1 e2 eL⟩ := by
  have h := table16_of hd hl hr
  have key : ∀ x y, coS (mul x y) = tm (tableOf16 mul) (coS x) (coS y) := by
    intro x y
    rw [expand coS ofCoS ofCoS_coS mul hd.add_left hd.add_right]
    rfl
  rw [← ofCoS_coS (mul _ _ - _), ← ofCoS_coS (-⟨0, octAssociator e1 e2 eL⟩)]
  congr 1
  rw [map_sub, map_neg, key, key, key, key, coS_x, coS_y, coS_assoc, SSTable.forced_lhs h,
    SSTable.forced_rhs h]
  abel

/-- **F — keeping the floor past the break forces the old level to associate.** A product on `SS`
meeting the demands and both floors makes `associator e₁ e₂ eL = 0` in `OO`. -/
theorem the_kept_floor_forces_the_old_level_to_associate (mul : SS → SS → SS)
    (hd : Demands oneOO mul) (hl : LeftFloor mul) (hr : RightFloor mul) :
    octAssociator e1 e2 eL = 0 := by
  have h := the_floor_defect_is_the_old_associator mul hd hl hr
  rw [hr, sub_self] at h
  have h' : (⟨0, octAssociator e1 e2 eL⟩ : SS) = 0 := neg_eq_zero.mp h.symm
  exact congrArg CD.im h'

/-- **F — THE FLOOR CANNOT BE KEPT PAST THE BREAK.** No product on `SS = CD OO` meets the demands
(additive, unital, the old half multiplying as `OO`, the new half the copy, the new unit squaring to
the half-turn, crossing the new unit reversing what crosses) together with both pairwise floors:
it would make the depth-3 break `associator e₁ e₂ eL` vanish. -/
theorem the_floor_cannot_be_kept_past_the_break (mul : SS → SS → SS) (hd : Demands oneOO mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) : False :=
  associator_e1_e2_eL_ne_zero (the_kept_floor_forces_the_old_level_to_associate mul hd hl hr)

/-! ## §4 — the norm route reaches the same wall -/

/-- The real coordinate on `SS`. -/
def rcS (x : SS) : ℤ := x.re.re.re.re

/-- The ambient line in `SS`. -/
def ambS (r : ℤ) : SS := ⟨⟨⟨⟨r, 0⟩, 0⟩, 0⟩, 0⟩

namespace SSNorm

open RET.Convergence.TheDoublingProductIsForcedByItsNormReading (sgv Qf Bf Qf_add Qf_neg Qf_E
  Bf_add_left Bf_add_right Bf_neg_left Bf_neg_right Bf_E_E)

/-- What the norm demands say about a table on `Fin 16`. -/
structure NTable16 (T : Fin 16 → Fin 16 → Fin 16 → ℤ) : Prop where
  read : ∀ u v, Qf T (tm T u v) = Qf T u * Qf T v
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 16, i.val < 8 → j.val < 8 → T i j = cdT16 i j
  copy : ∀ i : Fin 16, i.val < 8 → T i 8 = cdT16 i 8
  lift : T 8 8 = cdT16 8 8

variable {T : Fin 16 → Fin 16 → Fin 16 → ℤ}

theorem q_1_1 (h : NTable16 T) : T 1 1 = -E 0 :=
  (h.old 1 1 (by decide) (by decide)).trans (by decide)

theorem q_1_2 (h : NTable16 T) : T 1 2 = E 3 :=
  (h.old 1 2 (by decide) (by decide)).trans (by decide)

theorem q_1_3 (h : NTable16 T) : T 1 3 = -E 2 :=
  (h.old 1 3 (by decide) (by decide)).trans (by decide)

theorem q_1_4 (h : NTable16 T) : T 1 4 = E 5 :=
  (h.old 1 4 (by decide) (by decide)).trans (by decide)

theorem q_1_5 (h : NTable16 T) : T 1 5 = -E 4 :=
  (h.old 1 5 (by decide) (by decide)).trans (by decide)

theorem q_1_6 (h : NTable16 T) : T 1 6 = -E 7 :=
  (h.old 1 6 (by decide) (by decide)).trans (by decide)

theorem q_1_7 (h : NTable16 T) : T 1 7 = E 6 :=
  (h.old 1 7 (by decide) (by decide)).trans (by decide)

theorem q_1_8 (h : NTable16 T) : T 1 8 = E 9 :=
  (h.copy 1 (by decide)).trans (by decide)

theorem q_2_1 (h : NTable16 T) : T 2 1 = -E 3 :=
  (h.old 2 1 (by decide) (by decide)).trans (by decide)

theorem q_2_2 (h : NTable16 T) : T 2 2 = -E 0 :=
  (h.old 2 2 (by decide) (by decide)).trans (by decide)

theorem q_2_3 (h : NTable16 T) : T 2 3 = E 1 :=
  (h.old 2 3 (by decide) (by decide)).trans (by decide)

theorem q_2_4 (h : NTable16 T) : T 2 4 = E 6 :=
  (h.old 2 4 (by decide) (by decide)).trans (by decide)

theorem q_2_5 (h : NTable16 T) : T 2 5 = E 7 :=
  (h.old 2 5 (by decide) (by decide)).trans (by decide)

theorem q_2_6 (h : NTable16 T) : T 2 6 = -E 4 :=
  (h.old 2 6 (by decide) (by decide)).trans (by decide)

theorem q_2_7 (h : NTable16 T) : T 2 7 = -E 5 :=
  (h.old 2 7 (by decide) (by decide)).trans (by decide)

theorem q_2_8 (h : NTable16 T) : T 2 8 = E 10 :=
  (h.copy 2 (by decide)).trans (by decide)

theorem q_3_1 (h : NTable16 T) : T 3 1 = E 2 :=
  (h.old 3 1 (by decide) (by decide)).trans (by decide)

theorem q_3_2 (h : NTable16 T) : T 3 2 = -E 1 :=
  (h.old 3 2 (by decide) (by decide)).trans (by decide)

theorem q_3_3 (h : NTable16 T) : T 3 3 = -E 0 :=
  (h.old 3 3 (by decide) (by decide)).trans (by decide)

theorem q_3_4 (h : NTable16 T) : T 3 4 = E 7 :=
  (h.old 3 4 (by decide) (by decide)).trans (by decide)

theorem q_3_5 (h : NTable16 T) : T 3 5 = -E 6 :=
  (h.old 3 5 (by decide) (by decide)).trans (by decide)

theorem q_3_6 (h : NTable16 T) : T 3 6 = E 5 :=
  (h.old 3 6 (by decide) (by decide)).trans (by decide)

theorem q_3_7 (h : NTable16 T) : T 3 7 = -E 4 :=
  (h.old 3 7 (by decide) (by decide)).trans (by decide)

theorem q_3_8 (h : NTable16 T) : T 3 8 = E 11 :=
  (h.copy 3 (by decide)).trans (by decide)

theorem q_4_1 (h : NTable16 T) : T 4 1 = -E 5 :=
  (h.old 4 1 (by decide) (by decide)).trans (by decide)

theorem q_4_2 (h : NTable16 T) : T 4 2 = -E 6 :=
  (h.old 4 2 (by decide) (by decide)).trans (by decide)

theorem q_4_3 (h : NTable16 T) : T 4 3 = -E 7 :=
  (h.old 4 3 (by decide) (by decide)).trans (by decide)

theorem q_4_4 (h : NTable16 T) : T 4 4 = -E 0 :=
  (h.old 4 4 (by decide) (by decide)).trans (by decide)

theorem q_4_5 (h : NTable16 T) : T 4 5 = E 1 :=
  (h.old 4 5 (by decide) (by decide)).trans (by decide)

theorem q_4_6 (h : NTable16 T) : T 4 6 = E 2 :=
  (h.old 4 6 (by decide) (by decide)).trans (by decide)

theorem q_4_7 (h : NTable16 T) : T 4 7 = E 3 :=
  (h.old 4 7 (by decide) (by decide)).trans (by decide)

theorem q_4_8 (h : NTable16 T) : T 4 8 = E 12 :=
  (h.copy 4 (by decide)).trans (by decide)

theorem q_5_1 (h : NTable16 T) : T 5 1 = E 4 :=
  (h.old 5 1 (by decide) (by decide)).trans (by decide)

theorem q_5_2 (h : NTable16 T) : T 5 2 = -E 7 :=
  (h.old 5 2 (by decide) (by decide)).trans (by decide)

theorem q_5_3 (h : NTable16 T) : T 5 3 = E 6 :=
  (h.old 5 3 (by decide) (by decide)).trans (by decide)

theorem q_5_4 (h : NTable16 T) : T 5 4 = -E 1 :=
  (h.old 5 4 (by decide) (by decide)).trans (by decide)

theorem q_5_5 (h : NTable16 T) : T 5 5 = -E 0 :=
  (h.old 5 5 (by decide) (by decide)).trans (by decide)

theorem q_5_6 (h : NTable16 T) : T 5 6 = -E 3 :=
  (h.old 5 6 (by decide) (by decide)).trans (by decide)

theorem q_5_7 (h : NTable16 T) : T 5 7 = E 2 :=
  (h.old 5 7 (by decide) (by decide)).trans (by decide)

theorem q_5_8 (h : NTable16 T) : T 5 8 = E 13 :=
  (h.copy 5 (by decide)).trans (by decide)

theorem q_6_1 (h : NTable16 T) : T 6 1 = E 7 :=
  (h.old 6 1 (by decide) (by decide)).trans (by decide)

theorem q_6_2 (h : NTable16 T) : T 6 2 = E 4 :=
  (h.old 6 2 (by decide) (by decide)).trans (by decide)

theorem q_6_3 (h : NTable16 T) : T 6 3 = -E 5 :=
  (h.old 6 3 (by decide) (by decide)).trans (by decide)

theorem q_6_4 (h : NTable16 T) : T 6 4 = -E 2 :=
  (h.old 6 4 (by decide) (by decide)).trans (by decide)

theorem q_6_5 (h : NTable16 T) : T 6 5 = E 3 :=
  (h.old 6 5 (by decide) (by decide)).trans (by decide)

theorem q_6_6 (h : NTable16 T) : T 6 6 = -E 0 :=
  (h.old 6 6 (by decide) (by decide)).trans (by decide)

theorem q_6_7 (h : NTable16 T) : T 6 7 = -E 1 :=
  (h.old 6 7 (by decide) (by decide)).trans (by decide)

theorem q_6_8 (h : NTable16 T) : T 6 8 = E 14 :=
  (h.copy 6 (by decide)).trans (by decide)

theorem q_7_1 (h : NTable16 T) : T 7 1 = -E 6 :=
  (h.old 7 1 (by decide) (by decide)).trans (by decide)

theorem q_7_2 (h : NTable16 T) : T 7 2 = E 5 :=
  (h.old 7 2 (by decide) (by decide)).trans (by decide)

theorem q_7_3 (h : NTable16 T) : T 7 3 = E 4 :=
  (h.old 7 3 (by decide) (by decide)).trans (by decide)

theorem q_7_4 (h : NTable16 T) : T 7 4 = -E 3 :=
  (h.old 7 4 (by decide) (by decide)).trans (by decide)

theorem q_7_5 (h : NTable16 T) : T 7 5 = -E 2 :=
  (h.old 7 5 (by decide) (by decide)).trans (by decide)

theorem q_7_6 (h : NTable16 T) : T 7 6 = E 1 :=
  (h.old 7 6 (by decide) (by decide)).trans (by decide)

theorem q_7_7 (h : NTable16 T) : T 7 7 = -E 0 :=
  (h.old 7 7 (by decide) (by decide)).trans (by decide)

theorem q_7_8 (h : NTable16 T) : T 7 8 = E 15 :=
  (h.copy 7 (by decide)).trans (by decide)

theorem q_8_8 (h : NTable16 T) : T 8 8 = -E 0 :=
  h.lift.trans (by decide)

theorem ri_0_1_0_8 (h : NTable16 T) : -T 1 9 0 - T 8 1 0 - T 8 9 0 - T 9 1 0 - T 9 8 0 - T 9 9 0 -
    1 = 0 := by
  have H := h.read (E 0 + E 1) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_1_8 (h : NTable16 T) : -T 1 9 0 + T 8 1 0 - T 8 9 0 - T 9 1 0 - T 9 8 0 - T 9 9 0 -
    1 = 0 := by
  have H := h.read (E 0 + E 1) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_2_8 (h : NTable16 T) : -T 2 9 0 - T 3 9 0 + T 8 2 0 - T 8 3 0 - T 8 9 0 - T 9 2 0 -
    T 9 3 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_2 h, q_1_8 h,
      q_2_2 h, q_2_3 h, q_2_8 h, q_3_2 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_3_8 (h : NTable16 T) : T 2 9 0 - T 3 9 0 + T 8 2 0 + T 8 3 0 - T 8 9 0 + T 9 2 0 -
    T 9 3 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_3 h, q_1_8 h,
      q_2_2 h, q_2_3 h, q_2_8 h, q_3_2 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_4_8 (h : NTable16 T) : -T 4 9 0 - T 5 9 0 + T 8 4 0 - T 8 5 0 - T 8 9 0 - T 9 4 0 -
    T 9 5 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_4 h, q_1_8 h,
      q_4_4 h, q_4_5 h, q_4_8 h, q_5_4 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_5_8 (h : NTable16 T) : T 4 9 0 - T 5 9 0 + T 8 4 0 + T 8 5 0 - T 8 9 0 + T 9 4 0 -
    T 9 5 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_5 h, q_1_8 h,
      q_4_4 h, q_4_5 h, q_4_8 h, q_5_4 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_6_8 (h : NTable16 T) : -T 6 9 0 + T 7 9 0 + T 8 6 0 + T 8 7 0 - T 8 9 0 - T 9 6 0 +
    T 9 7 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_6 h, q_1_8 h,
      q_6_6 h, q_6_7 h, q_6_8 h, q_7_6 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_7_8 (h : NTable16 T) : -T 6 9 0 - T 7 9 0 - T 8 6 0 + T 8 7 0 - T 8 9 0 - T 9 6 0 -
    T 9 7 0 - T 9 8 0 - T 9 9 0 - 1 = 0 := by
  have H := h.read (E 0 + E 1) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_7 h, q_1_8 h,
      q_6_6 h, q_6_7 h, q_6_8 h, q_7_6 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_8_8 (h : NTable16 T) : -4 * T 8 9 0 - 4 * T 9 8 0 - 4 * T 9 9 0 - 4 = 0 := by
  have H := h.read (E 0 + E 1) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 2 0 - T 10 8 0 - T 2 10 0 - T 8 10 0 -
    T 8 2 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_1_8 (h : NTable16 T) : -T 10 1 0 - T 10 10 0 + T 10 3 0 - T 10 8 0 - T 1 10 0 +
    T 3 10 0 + T 8 1 0 - T 8 10 0 + T 8 3 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_3 h, q_1_8 h,
      q_2_1 h, q_2_2 h, q_2_8 h, q_3_1 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_2_8 (h : NTable16 T) : -T 10 10 0 - T 10 2 0 - T 10 8 0 - T 2 10 0 - T 8 10 0 +
    T 8 2 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_3_8 (h : NTable16 T) : -T 10 1 0 - T 10 10 0 - T 10 3 0 - T 10 8 0 - T 1 10 0 -
    T 3 10 0 - T 8 1 0 - T 8 10 0 + T 8 3 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_3 h, q_1_8 h,
      q_2_2 h, q_2_3 h, q_2_8 h, q_3_1 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_4_8 (h : NTable16 T) : -T 10 10 0 - T 10 4 0 - T 10 6 0 - T 10 8 0 - T 4 10 0 -
    T 6 10 0 - T 8 10 0 + T 8 4 0 - T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_4 h, q_2_8 h,
      q_4_4 h, q_4_6 h, q_4_8 h, q_6_4 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_5_8 (h : NTable16 T) : -T 10 10 0 - T 10 5 0 - T 10 7 0 - T 10 8 0 - T 5 10 0 -
    T 7 10 0 - T 8 10 0 + T 8 5 0 - T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_5 h, q_2_8 h,
      q_5_5 h, q_5_7 h, q_5_8 h, q_7_5 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_6_8 (h : NTable16 T) : -T 10 10 0 + T 10 4 0 - T 10 6 0 - T 10 8 0 + T 4 10 0 -
    T 6 10 0 - T 8 10 0 + T 8 4 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_6 h, q_2_8 h,
      q_4_4 h, q_4_6 h, q_4_8 h, q_6_4 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_7_8 (h : NTable16 T) : -T 10 10 0 + T 10 5 0 - T 10 7 0 - T 10 8 0 + T 5 10 0 -
    T 7 10 0 - T 8 10 0 + T 8 5 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 2) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_7 h, q_2_8 h,
      q_5_5 h, q_5_7 h, q_5_8 h, q_7_5 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_8_8 (h : NTable16 T) : -4 * T 10 10 0 - 4 * T 10 8 0 - 4 * T 8 10 0 - 4 = 0 := by
  have H := h.read (E 0 + E 2) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_0_8 (h : NTable16 T) : -T 11 11 0 - T 11 3 0 - T 11 8 0 - T 3 11 0 - T 8 11 0 -
    T 8 3 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_1_8 (h : NTable16 T) : -T 11 1 0 - T 11 11 0 - T 11 2 0 - T 11 8 0 - T 1 11 0 -
    T 2 11 0 + T 8 1 0 - T 8 11 0 - T 8 2 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_2 h, q_1_8 h,
      q_2_1 h, q_2_2 h, q_2_8 h, q_3_1 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_2_8 (h : NTable16 T) : T 11 1 0 - T 11 11 0 - T 11 2 0 - T 11 8 0 + T 1 11 0 -
    T 2 11 0 + T 8 1 0 - T 8 11 0 + T 8 2 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_2 h, q_1_8 h,
      q_2_1 h, q_2_2 h, q_2_8 h, q_3_2 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_3_8 (h : NTable16 T) : -T 11 11 0 - T 11 3 0 - T 11 8 0 - T 3 11 0 - T 8 11 0 +
    T 8 3 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_4_8 (h : NTable16 T) : -T 11 11 0 - T 11 4 0 - T 11 7 0 - T 11 8 0 - T 4 11 0 -
    T 7 11 0 - T 8 11 0 + T 8 4 0 - T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_4 h, q_3_8 h,
      q_4_4 h, q_4_7 h, q_4_8 h, q_7_4 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_5_8 (h : NTable16 T) : -T 11 11 0 - T 11 5 0 + T 11 6 0 - T 11 8 0 - T 5 11 0 +
    T 6 11 0 - T 8 11 0 + T 8 5 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_5 h, q_3_8 h,
      q_5_5 h, q_5_6 h, q_5_8 h, q_6_5 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_6_8 (h : NTable16 T) : -T 11 11 0 - T 11 5 0 - T 11 6 0 - T 11 8 0 - T 5 11 0 -
    T 6 11 0 - T 8 11 0 - T 8 5 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_6 h, q_3_8 h,
      q_5_5 h, q_5_6 h, q_5_8 h, q_6_5 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_7_8 (h : NTable16 T) : -T 11 11 0 + T 11 4 0 - T 11 7 0 - T 11 8 0 + T 4 11 0 -
    T 7 11 0 - T 8 11 0 + T 8 4 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 3) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_7 h, q_3_8 h,
      q_4_4 h, q_4_7 h, q_4_8 h, q_7_4 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_8_8 (h : NTable16 T) : -4 * T 11 11 0 - 4 * T 11 8 0 - 4 * T 8 11 0 - 4 = 0 := by
  have H := h.read (E 0 + E 3) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_0_8 (h : NTable16 T) : -T 12 12 0 - T 12 4 0 - T 12 8 0 - T 4 12 0 - T 8 12 0 -
    T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_1_8 (h : NTable16 T) : -T 12 1 0 - T 12 12 0 + T 12 5 0 - T 12 8 0 - T 1 12 0 +
    T 5 12 0 + T 8 1 0 - T 8 12 0 + T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_5 h, q_1_8 h,
      q_4_1 h, q_4_4 h, q_4_8 h, q_5_1 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_2_8 (h : NTable16 T) : -T 12 12 0 - T 12 2 0 + T 12 6 0 - T 12 8 0 - T 2 12 0 +
    T 6 12 0 - T 8 12 0 + T 8 2 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_6 h, q_2_8 h,
      q_4_2 h, q_4_4 h, q_4_8 h, q_6_2 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_3_8 (h : NTable16 T) : -T 12 12 0 - T 12 3 0 + T 12 7 0 - T 12 8 0 - T 3 12 0 +
    T 7 12 0 - T 8 12 0 + T 8 3 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_7 h, q_3_8 h,
      q_4_3 h, q_4_4 h, q_4_8 h, q_7_3 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_4_8 (h : NTable16 T) : -T 12 12 0 - T 12 4 0 - T 12 8 0 - T 4 12 0 - T 8 12 0 +
    T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_5_8 (h : NTable16 T) : -T 12 1 0 - T 12 12 0 - T 12 5 0 - T 12 8 0 - T 1 12 0 -
    T 5 12 0 - T 8 1 0 - T 8 12 0 + T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_5 h, q_1_8 h,
      q_4_4 h, q_4_5 h, q_4_8 h, q_5_1 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_6_8 (h : NTable16 T) : -T 12 12 0 - T 12 2 0 - T 12 6 0 - T 12 8 0 - T 2 12 0 -
    T 6 12 0 - T 8 12 0 - T 8 2 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_6 h, q_2_8 h,
      q_4_4 h, q_4_6 h, q_4_8 h, q_6_2 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_7_8 (h : NTable16 T) : -T 12 12 0 - T 12 3 0 - T 12 7 0 - T 12 8 0 - T 3 12 0 -
    T 7 12 0 - T 8 12 0 - T 8 3 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 4) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_7 h, q_3_8 h,
      q_4_4 h, q_4_7 h, q_4_8 h, q_7_3 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_4_8_8 (h : NTable16 T) : -4 * T 12 12 0 - 4 * T 12 8 0 - 4 * T 8 12 0 - 4 = 0 := by
  have H := h.read (E 0 + E 4) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_0_8 (h : NTable16 T) : -T 13 13 0 - T 13 5 0 - T 13 8 0 - T 5 13 0 - T 8 13 0 -
    T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_1_8 (h : NTable16 T) : -T 13 1 0 - T 13 13 0 - T 13 4 0 - T 13 8 0 - T 1 13 0 -
    T 4 13 0 + T 8 1 0 - T 8 13 0 - T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_4 h, q_1_8 h,
      q_4_1 h, q_4_4 h, q_4_8 h, q_5_1 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_2_8 (h : NTable16 T) : -T 13 13 0 - T 13 2 0 + T 13 7 0 - T 13 8 0 - T 2 13 0 +
    T 7 13 0 - T 8 13 0 + T 8 2 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_7 h, q_2_8 h,
      q_5_2 h, q_5_5 h, q_5_8 h, q_7_2 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_3_8 (h : NTable16 T) : -T 13 13 0 - T 13 3 0 - T 13 6 0 - T 13 8 0 - T 3 13 0 -
    T 6 13 0 - T 8 13 0 + T 8 3 0 - T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_6 h, q_3_8 h,
      q_5_3 h, q_5_5 h, q_5_8 h, q_6_3 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_4_8 (h : NTable16 T) : T 13 1 0 - T 13 13 0 - T 13 4 0 - T 13 8 0 + T 1 13 0 -
    T 4 13 0 + T 8 1 0 - T 8 13 0 + T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_4 h, q_1_8 h,
      q_4_1 h, q_4_4 h, q_4_8 h, q_5_4 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_5_8 (h : NTable16 T) : -T 13 13 0 - T 13 5 0 - T 13 8 0 - T 5 13 0 - T 8 13 0 +
    T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_6_8 (h : NTable16 T) : -T 13 13 0 + T 13 3 0 - T 13 6 0 - T 13 8 0 + T 3 13 0 -
    T 6 13 0 - T 8 13 0 + T 8 3 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_6 h, q_3_8 h,
      q_5_5 h, q_5_6 h, q_5_8 h, q_6_3 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_7_8 (h : NTable16 T) : -T 13 13 0 - T 13 2 0 - T 13 7 0 - T 13 8 0 - T 2 13 0 -
    T 7 13 0 - T 8 13 0 - T 8 2 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 5) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_7 h, q_2_8 h,
      q_5_5 h, q_5_7 h, q_5_8 h, q_7_2 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_5_8_8 (h : NTable16 T) : -4 * T 13 13 0 - 4 * T 13 8 0 - 4 * T 8 13 0 - 4 = 0 := by
  have H := h.read (E 0 + E 5) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_0_8 (h : NTable16 T) : -T 14 14 0 - T 14 6 0 - T 14 8 0 - T 6 14 0 - T 8 14 0 -
    T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_1_8 (h : NTable16 T) : -T 14 1 0 - T 14 14 0 - T 14 7 0 - T 14 8 0 - T 1 14 0 -
    T 7 14 0 + T 8 1 0 - T 8 14 0 - T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_7 h, q_1_8 h,
      q_6_1 h, q_6_6 h, q_6_8 h, q_7_1 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_2_8 (h : NTable16 T) : -T 14 14 0 - T 14 2 0 - T 14 4 0 - T 14 8 0 - T 2 14 0 -
    T 4 14 0 - T 8 14 0 + T 8 2 0 - T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_4 h, q_2_8 h,
      q_4_2 h, q_4_4 h, q_4_8 h, q_6_2 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_3_8 (h : NTable16 T) : -T 14 14 0 - T 14 3 0 + T 14 5 0 - T 14 8 0 - T 3 14 0 +
    T 5 14 0 - T 8 14 0 + T 8 3 0 + T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_5 h, q_3_8 h,
      q_5_3 h, q_5_5 h, q_5_8 h, q_6_3 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_4_8 (h : NTable16 T) : -T 14 14 0 + T 14 2 0 - T 14 4 0 - T 14 8 0 + T 2 14 0 -
    T 4 14 0 - T 8 14 0 + T 8 2 0 + T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_4 h, q_2_8 h,
      q_4_2 h, q_4_4 h, q_4_8 h, q_6_4 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_5_8 (h : NTable16 T) : -T 14 14 0 - T 14 3 0 - T 14 5 0 - T 14 8 0 - T 3 14 0 -
    T 5 14 0 - T 8 14 0 - T 8 3 0 + T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_5 h, q_3_8 h,
      q_5_3 h, q_5_5 h, q_5_8 h, q_6_5 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_6_8 (h : NTable16 T) : -T 14 14 0 - T 14 6 0 - T 14 8 0 - T 6 14 0 - T 8 14 0 +
    T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_7_8 (h : NTable16 T) : T 14 1 0 - T 14 14 0 - T 14 7 0 - T 14 8 0 + T 1 14 0 -
    T 7 14 0 + T 8 1 0 - T 8 14 0 + T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 6) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_7 h, q_1_8 h,
      q_6_6 h, q_6_7 h, q_6_8 h, q_7_1 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_6_8_8 (h : NTable16 T) : -4 * T 14 14 0 - 4 * T 14 8 0 - 4 * T 8 14 0 - 4 = 0 := by
  have H := h.read (E 0 + E 6) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_0_8 (h : NTable16 T) : -T 15 15 0 - T 15 7 0 - T 15 8 0 - T 7 15 0 - T 8 15 0 -
    T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_1_8 (h : NTable16 T) : -T 15 1 0 - T 15 15 0 + T 15 6 0 - T 15 8 0 - T 1 15 0 +
    T 6 15 0 + T 8 1 0 - T 8 15 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 1 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_6 h, q_1_8 h,
      q_6_1 h, q_6_6 h, q_6_8 h, q_7_1 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_2_8 (h : NTable16 T) : -T 15 15 0 - T 15 2 0 - T 15 5 0 - T 15 8 0 - T 2 15 0 -
    T 5 15 0 - T 8 15 0 + T 8 2 0 - T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 2 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_5 h, q_2_8 h,
      q_5_2 h, q_5_5 h, q_5_8 h, q_7_2 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_3_8 (h : NTable16 T) : -T 15 15 0 - T 15 3 0 - T 15 4 0 - T 15 8 0 - T 3 15 0 -
    T 4 15 0 - T 8 15 0 + T 8 3 0 - T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 3 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_4 h, q_3_8 h,
      q_4_3 h, q_4_4 h, q_4_8 h, q_7_3 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_4_8 (h : NTable16 T) : -T 15 15 0 + T 15 3 0 - T 15 4 0 - T 15 8 0 + T 3 15 0 -
    T 4 15 0 - T 8 15 0 + T 8 3 0 + T 8 4 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 4 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_4 h, q_3_8 h,
      q_4_3 h, q_4_4 h, q_4_8 h, q_7_4 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_5_8 (h : NTable16 T) : -T 15 15 0 + T 15 2 0 - T 15 5 0 - T 15 8 0 + T 2 15 0 -
    T 5 15 0 - T 8 15 0 + T 8 2 0 + T 8 5 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 5 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_5 h, q_2_8 h,
      q_5_2 h, q_5_5 h, q_5_8 h, q_7_5 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_6_8 (h : NTable16 T) : -T 15 1 0 - T 15 15 0 - T 15 6 0 - T 15 8 0 - T 1 15 0 -
    T 6 15 0 - T 8 1 0 - T 8 15 0 + T 8 6 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 6 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_6 h, q_1_8 h,
      q_6_1 h, q_6_6 h, q_6_8 h, q_7_6 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_7_8 (h : NTable16 T) : -T 15 15 0 - T 15 7 0 - T 15 8 0 - T 7 15 0 - T 8 15 0 +
    T 8 7 0 - 1 = 0 := by
  have H := h.read (E 0 + E 7) (E 7 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_7_8_8 (h : NTable16 T) : -4 * T 15 15 0 - 4 * T 15 8 0 - 4 * T 8 15 0 - 4 = 0 := by
  have H := h.read (E 0 + E 7) (E 8 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_1_0_8 (h : NTable16 T) : -4 * T 1 9 0 - 4 * T 9 1 0 - 4 * T 9 9 0 - 4 = 0 := by
  have H := h.read (E 1 + E 1) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_2_0_8 (h : NTable16 T) : -T 10 1 0 - T 10 10 0 - T 10 2 0 - T 10 9 0 - T 1 10 0 -
    T 1 9 0 - T 2 10 0 - T 2 9 0 - T 9 1 0 - T 9 10 0 - T 9 2 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 2) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_2 h, q_1_8 h,
      q_2_1 h, q_2_2 h, q_2_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_3_0_8 (h : NTable16 T) : -T 11 1 0 - T 11 11 0 - T 11 3 0 - T 11 9 0 - T 1 11 0 -
    T 1 9 0 - T 3 11 0 - T 3 9 0 - T 9 1 0 - T 9 11 0 - T 9 3 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 3) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_3 h, q_1_8 h,
      q_3_1 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_4_0_8 (h : NTable16 T) : -T 12 1 0 - T 12 12 0 - T 12 4 0 - T 12 9 0 - T 1 12 0 -
    T 1 9 0 - T 4 12 0 - T 4 9 0 - T 9 1 0 - T 9 12 0 - T 9 4 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 4) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_4 h, q_1_8 h,
      q_4_1 h, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_5_0_8 (h : NTable16 T) : -T 13 1 0 - T 13 13 0 - T 13 5 0 - T 13 9 0 - T 1 13 0 -
    T 1 9 0 - T 5 13 0 - T 5 9 0 - T 9 1 0 - T 9 13 0 - T 9 5 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_5 h, q_1_8 h,
      q_5_1 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_6_0_8 (h : NTable16 T) : -T 14 1 0 - T 14 14 0 - T 14 6 0 - T 14 9 0 - T 1 14 0 -
    T 1 9 0 - T 6 14 0 - T 6 9 0 - T 9 1 0 - T 9 14 0 - T 9 6 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_6 h, q_1_8 h,
      q_6_1 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_7_0_8 (h : NTable16 T) : -T 15 1 0 - T 15 15 0 - T 15 7 0 - T 15 9 0 - T 1 15 0 -
    T 1 9 0 - T 7 15 0 - T 7 9 0 - T 9 1 0 - T 9 15 0 - T 9 7 0 - T 9 9 0 - 2 = 0 := by
  have H := h.read (E 1 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_1_1 h, q_1_7 h, q_1_8 h,
      q_7_1 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_2_0_8 (h : NTable16 T) : -4 * T 10 10 0 - 4 * T 10 2 0 - 4 * T 2 10 0 - 4 = 0 := by
  have H := h.read (E 2 + E 2) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_3_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 11 0 - T 10 2 0 - T 10 3 0 - T 11 10 0 -
    T 11 11 0 - T 11 2 0 - T 11 3 0 - T 2 10 0 - T 2 11 0 - T 3 10 0 - T 3 11 0 - 2 = 0 := by
  have H := h.read (E 2 + E 3) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_3 h, q_2_8 h,
      q_3_2 h, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_4_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 12 0 - T 10 2 0 - T 10 4 0 - T 12 10 0 -
    T 12 12 0 - T 12 2 0 - T 12 4 0 - T 2 10 0 - T 2 12 0 - T 4 10 0 - T 4 12 0 - 2 = 0 := by
  have H := h.read (E 2 + E 4) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_4 h, q_2_8 h,
      q_4_2 h, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_5_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 13 0 - T 10 2 0 - T 10 5 0 - T 13 10 0 -
    T 13 13 0 - T 13 2 0 - T 13 5 0 - T 2 10 0 - T 2 13 0 - T 5 10 0 - T 5 13 0 - 2 = 0 := by
  have H := h.read (E 2 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_5 h, q_2_8 h,
      q_5_2 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_6_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 14 0 - T 10 2 0 - T 10 6 0 - T 14 10 0 -
    T 14 14 0 - T 14 2 0 - T 14 6 0 - T 2 10 0 - T 2 14 0 - T 6 10 0 - T 6 14 0 - 2 = 0 := by
  have H := h.read (E 2 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_6 h, q_2_8 h,
      q_6_2 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_7_0_8 (h : NTable16 T) : -T 10 10 0 - T 10 15 0 - T 10 2 0 - T 10 7 0 - T 15 10 0 -
    T 15 15 0 - T 15 2 0 - T 15 7 0 - T 2 10 0 - T 2 15 0 - T 7 10 0 - T 7 15 0 - 2 = 0 := by
  have H := h.read (E 2 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_2_2 h, q_2_7 h, q_2_8 h,
      q_7_2 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_3_0_8 (h : NTable16 T) : -4 * T 11 11 0 - 4 * T 11 3 0 - 4 * T 3 11 0 - 4 = 0 := by
  have H := h.read (E 3 + E 3) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_4_0_8 (h : NTable16 T) : -T 11 11 0 - T 11 12 0 - T 11 3 0 - T 11 4 0 - T 12 11 0 -
    T 12 12 0 - T 12 3 0 - T 12 4 0 - T 3 11 0 - T 3 12 0 - T 4 11 0 - T 4 12 0 - 2 = 0 := by
  have H := h.read (E 3 + E 4) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_4 h, q_3_8 h,
      q_4_3 h, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_5_0_8 (h : NTable16 T) : -T 11 11 0 - T 11 13 0 - T 11 3 0 - T 11 5 0 - T 13 11 0 -
    T 13 13 0 - T 13 3 0 - T 13 5 0 - T 3 11 0 - T 3 13 0 - T 5 11 0 - T 5 13 0 - 2 = 0 := by
  have H := h.read (E 3 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_5 h, q_3_8 h,
      q_5_3 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_6_0_8 (h : NTable16 T) : -T 11 11 0 - T 11 14 0 - T 11 3 0 - T 11 6 0 - T 14 11 0 -
    T 14 14 0 - T 14 3 0 - T 14 6 0 - T 3 11 0 - T 3 14 0 - T 6 11 0 - T 6 14 0 - 2 = 0 := by
  have H := h.read (E 3 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_6 h, q_3_8 h,
      q_6_3 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_7_0_8 (h : NTable16 T) : -T 11 11 0 - T 11 15 0 - T 11 3 0 - T 11 7 0 - T 15 11 0 -
    T 15 15 0 - T 15 3 0 - T 15 7 0 - T 3 11 0 - T 3 15 0 - T 7 11 0 - T 7 15 0 - 2 = 0 := by
  have H := h.read (E 3 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_3_3 h, q_3_7 h, q_3_8 h,
      q_7_3 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_4_4_0_8 (h : NTable16 T) : -4 * T 12 12 0 - 4 * T 12 4 0 - 4 * T 4 12 0 - 4 = 0 := by
  have H := h.read (E 4 + E 4) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_4_5_0_8 (h : NTable16 T) : -T 12 12 0 - T 12 13 0 - T 12 4 0 - T 12 5 0 - T 13 12 0 -
    T 13 13 0 - T 13 4 0 - T 13 5 0 - T 4 12 0 - T 4 13 0 - T 5 12 0 - T 5 13 0 - 2 = 0 := by
  have H := h.read (E 4 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_5 h, q_4_8 h,
      q_5_4 h, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_4_6_0_8 (h : NTable16 T) : -T 12 12 0 - T 12 14 0 - T 12 4 0 - T 12 6 0 - T 14 12 0 -
    T 14 14 0 - T 14 4 0 - T 14 6 0 - T 4 12 0 - T 4 14 0 - T 6 12 0 - T 6 14 0 - 2 = 0 := by
  have H := h.read (E 4 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_6 h, q_4_8 h,
      q_6_4 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_4_7_0_8 (h : NTable16 T) : -T 12 12 0 - T 12 15 0 - T 12 4 0 - T 12 7 0 - T 15 12 0 -
    T 15 15 0 - T 15 4 0 - T 15 7 0 - T 4 12 0 - T 4 15 0 - T 7 12 0 - T 7 15 0 - 2 = 0 := by
  have H := h.read (E 4 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_4_4 h, q_4_7 h, q_4_8 h,
      q_7_4 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_5_5_0_8 (h : NTable16 T) : -4 * T 13 13 0 - 4 * T 13 5 0 - 4 * T 5 13 0 - 4 = 0 := by
  have H := h.read (E 5 + E 5) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_5_6_0_8 (h : NTable16 T) : -T 13 13 0 - T 13 14 0 - T 13 5 0 - T 13 6 0 - T 14 13 0 -
    T 14 14 0 - T 14 5 0 - T 14 6 0 - T 5 13 0 - T 5 14 0 - T 6 13 0 - T 6 14 0 - 2 = 0 := by
  have H := h.read (E 5 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_6 h, q_5_8 h,
      q_6_5 h, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_5_7_0_8 (h : NTable16 T) : -T 13 13 0 - T 13 15 0 - T 13 5 0 - T 13 7 0 - T 15 13 0 -
    T 15 15 0 - T 15 5 0 - T 15 7 0 - T 5 13 0 - T 5 15 0 - T 7 13 0 - T 7 15 0 - 2 = 0 := by
  have H := h.read (E 5 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_5_5 h, q_5_7 h, q_5_8 h,
      q_7_5 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_6_6_0_8 (h : NTable16 T) : -4 * T 14 14 0 - 4 * T 14 6 0 - 4 * T 6 14 0 - 4 = 0 := by
  have H := h.read (E 6 + E 6) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_6_6 h, q_6_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_6_7_0_8 (h : NTable16 T) : -T 14 14 0 - T 14 15 0 - T 14 6 0 - T 14 7 0 - T 15 14 0 -
    T 15 15 0 - T 15 6 0 - T 15 7 0 - T 6 14 0 - T 6 15 0 - T 7 14 0 - T 7 15 0 - 2 = 0 := by
  have H := h.read (E 6 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_6_6 h, q_6_7 h, q_6_8 h,
      q_7_6 h, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_7_7_0_8 (h : NTable16 T) : -4 * T 15 15 0 - 4 * T 15 7 0 - 4 * T 7 15 0 - 4 = 0 := by
  have H := h.read (E 7 + E 7) (E 0 + E 8)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, q_7_7 h, q_7_8 h, q_8_8 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem S_0_0 (h : NTable16 T) :
    sgv (0 : Fin 16) * T 0 0 0 + sgv (0 : Fin 16) * T 0 0 0 =
      if (0 : Fin 16) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, E, Pi.single_apply, Fin.isValue,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_1 (h : NTable16 T) :
    sgv (1 : Fin 16) * T 0 1 0 + sgv (0 : Fin 16) * T 1 0 0 =
      if (0 : Fin 16) = 1 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_2 (h : NTable16 T) :
    sgv (2 : Fin 16) * T 0 2 0 + sgv (0 : Fin 16) * T 2 0 0 =
      if (0 : Fin 16) = 2 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_3 (h : NTable16 T) :
    sgv (3 : Fin 16) * T 0 3 0 + sgv (0 : Fin 16) * T 3 0 0 =
      if (0 : Fin 16) = 3 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_4 (h : NTable16 T) :
    sgv (4 : Fin 16) * T 0 4 0 + sgv (0 : Fin 16) * T 4 0 0 =
      if (0 : Fin 16) = 4 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 0 5 0 + sgv (0 : Fin 16) * T 5 0 0 =
      if (0 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 0 6 0 + sgv (0 : Fin 16) * T 6 0 0 =
      if (0 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 0 7 0 + sgv (0 : Fin 16) * T 7 0 0 =
      if (0 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 0 8 0 + sgv (0 : Fin 16) * T 8 0 0 =
      if (0 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 0 9 0 + sgv (0 : Fin 16) * T 9 0 0 =
      if (0 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 0 10 0 + sgv (0 : Fin 16) * T 10 0 0 =
      if (0 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 0 11 0 + sgv (0 : Fin 16) * T 11 0 0 =
      if (0 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 0 12 0 + sgv (0 : Fin 16) * T 12 0 0 =
      if (0 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 0 13 0 + sgv (0 : Fin 16) * T 13 0 0 =
      if (0 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 0 14 0 + sgv (0 : Fin 16) * T 14 0 0 =
      if (0 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_0_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 0 15 0 + sgv (0 : Fin 16) * T 15 0 0 =
      if (0 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_1 (h : NTable16 T) :
    sgv (1 : Fin 16) * T 1 1 0 + sgv (1 : Fin 16) * T 1 1 0 =
      if (1 : Fin 16) = 1 then 2 else 0 := by
  simp only [sgv, q_1_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_2 (h : NTable16 T) :
    sgv (2 : Fin 16) * T 1 2 0 + sgv (1 : Fin 16) * T 2 1 0 =
      if (1 : Fin 16) = 2 then 2 else 0 := by
  simp only [sgv, q_1_2 h, q_2_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_3 (h : NTable16 T) :
    sgv (3 : Fin 16) * T 1 3 0 + sgv (1 : Fin 16) * T 3 1 0 =
      if (1 : Fin 16) = 3 then 2 else 0 := by
  simp only [sgv, q_1_3 h, q_3_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_4 (h : NTable16 T) :
    sgv (4 : Fin 16) * T 1 4 0 + sgv (1 : Fin 16) * T 4 1 0 =
      if (1 : Fin 16) = 4 then 2 else 0 := by
  simp only [sgv, q_1_4 h, q_4_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 1 5 0 + sgv (1 : Fin 16) * T 5 1 0 =
      if (1 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, q_1_5 h, q_5_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 1 6 0 + sgv (1 : Fin 16) * T 6 1 0 =
      if (1 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_1_6 h, q_6_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 1 7 0 + sgv (1 : Fin 16) * T 7 1 0 =
      if (1 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_1_7 h, q_7_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_1_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 1 8 0 + sgv (1 : Fin 16) * T 8 1 0 =
      if (1 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_1_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  omega

theorem S_1_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 1 9 0 + sgv (1 : Fin 16) * T 9 1 0 =
      if (1 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  omega

theorem S_1_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 1 10 0 + sgv (1 : Fin 16) * T 10 1 0 =
      if (1 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_1_8 := ri_0_2_1_8 h
  have I_0_2_3_8 := ri_0_2_3_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  omega

theorem S_1_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 1 11 0 + sgv (1 : Fin 16) * T 11 1 0 =
      if (1 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_3_1_8 := ri_0_3_1_8 h
  have I_0_3_2_8 := ri_0_3_2_8 h
  omega

theorem S_1_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 1 12 0 + sgv (1 : Fin 16) * T 12 1 0 =
      if (1 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_1_8 := ri_0_4_1_8 h
  have I_0_4_5_8 := ri_0_4_5_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  omega

theorem S_1_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 1 13 0 + sgv (1 : Fin 16) * T 13 1 0 =
      if (1 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_0_5_1_8 := ri_0_5_1_8 h
  have I_0_5_4_8 := ri_0_5_4_8 h
  omega

theorem S_1_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 1 14 0 + sgv (1 : Fin 16) * T 14 1 0 =
      if (1 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_1_8 := ri_0_6_1_8 h
  have I_0_6_7_8 := ri_0_6_7_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_1_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 1 15 0 + sgv (1 : Fin 16) * T 15 1 0 =
      if (1 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  have I_0_7_1_8 := ri_0_7_1_8 h
  have I_0_7_6_8 := ri_0_7_6_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  omega

theorem S_2_2 (h : NTable16 T) :
    sgv (2 : Fin 16) * T 2 2 0 + sgv (2 : Fin 16) * T 2 2 0 =
      if (2 : Fin 16) = 2 then 2 else 0 := by
  simp only [sgv, q_2_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_3 (h : NTable16 T) :
    sgv (3 : Fin 16) * T 2 3 0 + sgv (2 : Fin 16) * T 3 2 0 =
      if (2 : Fin 16) = 3 then 2 else 0 := by
  simp only [sgv, q_2_3 h, q_3_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_4 (h : NTable16 T) :
    sgv (4 : Fin 16) * T 2 4 0 + sgv (2 : Fin 16) * T 4 2 0 =
      if (2 : Fin 16) = 4 then 2 else 0 := by
  simp only [sgv, q_2_4 h, q_4_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 2 5 0 + sgv (2 : Fin 16) * T 5 2 0 =
      if (2 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, q_2_5 h, q_5_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 2 6 0 + sgv (2 : Fin 16) * T 6 2 0 =
      if (2 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_2_6 h, q_6_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 2 7 0 + sgv (2 : Fin 16) * T 7 2 0 =
      if (2 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_2_7 h, q_7_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_2_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 2 8 0 + sgv (2 : Fin 16) * T 8 2 0 =
      if (2 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_2_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  omega

theorem S_2_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 2 9 0 + sgv (2 : Fin 16) * T 9 2 0 =
      if (2 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_2_8 := ri_0_1_2_8 h
  have I_0_1_3_8 := ri_0_1_3_8 h
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  omega

theorem S_2_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 2 10 0 + sgv (2 : Fin 16) * T 10 2 0 =
      if (2 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  omega

theorem S_2_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 2 11 0 + sgv (2 : Fin 16) * T 11 2 0 =
      if (2 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_3_1_8 := ri_0_3_1_8 h
  have I_0_3_2_8 := ri_0_3_2_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  omega

theorem S_2_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 2 12 0 + sgv (2 : Fin 16) * T 12 2 0 =
      if (2 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_2_8 := ri_0_4_2_8 h
  have I_0_4_6_8 := ri_0_4_6_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_2_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 2 13 0 + sgv (2 : Fin 16) * T 13 2 0 =
      if (2 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_2_8 := ri_0_5_2_8 h
  have I_0_5_7_8 := ri_0_5_7_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_2_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 2 14 0 + sgv (2 : Fin 16) * T 14 2 0 =
      if (2 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_0_6_2_8 := ri_0_6_2_8 h
  have I_0_6_4_8 := ri_0_6_4_8 h
  omega

theorem S_2_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 2 15 0 + sgv (2 : Fin 16) * T 15 2 0 =
      if (2 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  have I_0_7_2_8 := ri_0_7_2_8 h
  have I_0_7_5_8 := ri_0_7_5_8 h
  omega

theorem S_3_3 (h : NTable16 T) :
    sgv (3 : Fin 16) * T 3 3 0 + sgv (3 : Fin 16) * T 3 3 0 =
      if (3 : Fin 16) = 3 then 2 else 0 := by
  simp only [sgv, q_3_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_3_4 (h : NTable16 T) :
    sgv (4 : Fin 16) * T 3 4 0 + sgv (3 : Fin 16) * T 4 3 0 =
      if (3 : Fin 16) = 4 then 2 else 0 := by
  simp only [sgv, q_3_4 h, q_4_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_3_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 3 5 0 + sgv (3 : Fin 16) * T 5 3 0 =
      if (3 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, q_3_5 h, q_5_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_3_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 3 6 0 + sgv (3 : Fin 16) * T 6 3 0 =
      if (3 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_3_6 h, q_6_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_3_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 3 7 0 + sgv (3 : Fin 16) * T 7 3 0 =
      if (3 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_3_7 h, q_7_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_3_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 3 8 0 + sgv (3 : Fin 16) * T 8 3 0 =
      if (3 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_3_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  omega

theorem S_3_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 3 9 0 + sgv (3 : Fin 16) * T 9 3 0 =
      if (3 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_2_8 := ri_0_1_2_8 h
  have I_0_1_3_8 := ri_0_1_3_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  omega

theorem S_3_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 3 10 0 + sgv (3 : Fin 16) * T 10 3 0 =
      if (3 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_2_1_8 := ri_0_2_1_8 h
  have I_0_2_3_8 := ri_0_2_3_8 h
  omega

theorem S_3_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 3 11 0 + sgv (3 : Fin 16) * T 11 3 0 =
      if (3 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  omega

theorem S_3_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 3 12 0 + sgv (3 : Fin 16) * T 12 3 0 =
      if (3 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_3_8 := ri_0_4_3_8 h
  have I_0_4_7_8 := ri_0_4_7_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_3_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 3 13 0 + sgv (3 : Fin 16) * T 13 3 0 =
      if (3 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_3_8 := ri_0_5_3_8 h
  have I_0_5_6_8 := ri_0_5_6_8 h
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_3_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 3 14 0 + sgv (3 : Fin 16) * T 14 3 0 =
      if (3 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  have I_0_6_3_8 := ri_0_6_3_8 h
  have I_0_6_5_8 := ri_0_6_5_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  omega

theorem S_3_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 3 15 0 + sgv (3 : Fin 16) * T 15 3 0 =
      if (3 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_0_7_3_8 := ri_0_7_3_8 h
  have I_0_7_4_8 := ri_0_7_4_8 h
  omega

theorem S_4_4 (h : NTable16 T) :
    sgv (4 : Fin 16) * T 4 4 0 + sgv (4 : Fin 16) * T 4 4 0 =
      if (4 : Fin 16) = 4 then 2 else 0 := by
  simp only [sgv, q_4_4 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_4_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 4 5 0 + sgv (4 : Fin 16) * T 5 4 0 =
      if (4 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, q_4_5 h, q_5_4 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_4_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 4 6 0 + sgv (4 : Fin 16) * T 6 4 0 =
      if (4 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_4_6 h, q_6_4 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_4_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 4 7 0 + sgv (4 : Fin 16) * T 7 4 0 =
      if (4 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_4_7 h, q_7_4 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_4_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 4 8 0 + sgv (4 : Fin 16) * T 8 4 0 =
      if (4 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_4_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  omega

theorem S_4_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 4 9 0 + sgv (4 : Fin 16) * T 9 4 0 =
      if (4 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_4_8 := ri_0_1_4_8 h
  have I_0_1_5_8 := ri_0_1_5_8 h
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  omega

theorem S_4_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 4 10 0 + sgv (4 : Fin 16) * T 10 4 0 =
      if (4 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_4_8 := ri_0_2_4_8 h
  have I_0_2_6_8 := ri_0_2_6_8 h
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_4_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 4 11 0 + sgv (4 : Fin 16) * T 11 4 0 =
      if (4 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_4_8 := ri_0_3_4_8 h
  have I_0_3_7_8 := ri_0_3_7_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_4_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 4 12 0 + sgv (4 : Fin 16) * T 12 4 0 =
      if (4 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  omega

theorem S_4_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 4 13 0 + sgv (4 : Fin 16) * T 13 4 0 =
      if (4 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_5_1_8 := ri_0_5_1_8 h
  have I_0_5_4_8 := ri_0_5_4_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  omega

theorem S_4_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 4 14 0 + sgv (4 : Fin 16) * T 14 4 0 =
      if (4 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_6_2_8 := ri_0_6_2_8 h
  have I_0_6_4_8 := ri_0_6_4_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  omega

theorem S_4_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 4 15 0 + sgv (4 : Fin 16) * T 15 4 0 =
      if (4 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_7_3_8 := ri_0_7_3_8 h
  have I_0_7_4_8 := ri_0_7_4_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  omega

theorem S_5_5 (h : NTable16 T) :
    sgv (5 : Fin 16) * T 5 5 0 + sgv (5 : Fin 16) * T 5 5 0 =
      if (5 : Fin 16) = 5 then 2 else 0 := by
  simp only [sgv, q_5_5 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_5_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 5 6 0 + sgv (5 : Fin 16) * T 6 5 0 =
      if (5 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_5_6 h, q_6_5 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_5_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 5 7 0 + sgv (5 : Fin 16) * T 7 5 0 =
      if (5 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_5_7 h, q_7_5 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_5_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 5 8 0 + sgv (5 : Fin 16) * T 8 5 0 =
      if (5 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_5_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  omega

theorem S_5_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 5 9 0 + sgv (5 : Fin 16) * T 9 5 0 =
      if (5 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_4_8 := ri_0_1_4_8 h
  have I_0_1_5_8 := ri_0_1_5_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  omega

theorem S_5_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 5 10 0 + sgv (5 : Fin 16) * T 10 5 0 =
      if (5 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_5_8 := ri_0_2_5_8 h
  have I_0_2_7_8 := ri_0_2_7_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_5_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 5 11 0 + sgv (5 : Fin 16) * T 11 5 0 =
      if (5 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_5_8 := ri_0_3_5_8 h
  have I_0_3_6_8 := ri_0_3_6_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_5_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 5 12 0 + sgv (5 : Fin 16) * T 12 5 0 =
      if (5 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_4_1_8 := ri_0_4_1_8 h
  have I_0_4_5_8 := ri_0_4_5_8 h
  omega

theorem S_5_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 5 13 0 + sgv (5 : Fin 16) * T 13 5 0 =
      if (5 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  omega

theorem S_5_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 5 14 0 + sgv (5 : Fin 16) * T 14 5 0 =
      if (5 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_6_3_8 := ri_0_6_3_8 h
  have I_0_6_5_8 := ri_0_6_5_8 h
  omega

theorem S_5_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 5 15 0 + sgv (5 : Fin 16) * T 15 5 0 =
      if (5 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_7_2_8 := ri_0_7_2_8 h
  have I_0_7_5_8 := ri_0_7_5_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  omega

theorem S_6_6 (h : NTable16 T) :
    sgv (6 : Fin 16) * T 6 6 0 + sgv (6 : Fin 16) * T 6 6 0 =
      if (6 : Fin 16) = 6 then 2 else 0 := by
  simp only [sgv, q_6_6 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_6_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 6 7 0 + sgv (6 : Fin 16) * T 7 6 0 =
      if (6 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_6_7 h, q_7_6 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_6_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 6 8 0 + sgv (6 : Fin 16) * T 8 6 0 =
      if (6 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_6_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_6_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 6 9 0 + sgv (6 : Fin 16) * T 9 6 0 =
      if (6 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_6_8 := ri_0_1_6_8 h
  have I_0_1_7_8 := ri_0_1_7_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_6_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 6 10 0 + sgv (6 : Fin 16) * T 10 6 0 =
      if (6 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_4_8 := ri_0_2_4_8 h
  have I_0_2_6_8 := ri_0_2_6_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  omega

theorem S_6_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 6 11 0 + sgv (6 : Fin 16) * T 11 6 0 =
      if (6 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_5_8 := ri_0_3_5_8 h
  have I_0_3_6_8 := ri_0_3_6_8 h
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  omega

theorem S_6_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 6 12 0 + sgv (6 : Fin 16) * T 12 6 0 =
      if (6 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_4_2_8 := ri_0_4_2_8 h
  have I_0_4_6_8 := ri_0_4_6_8 h
  omega

theorem S_6_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 6 13 0 + sgv (6 : Fin 16) * T 13 6 0 =
      if (6 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_5_3_8 := ri_0_5_3_8 h
  have I_0_5_6_8 := ri_0_5_6_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  omega

theorem S_6_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 6 14 0 + sgv (6 : Fin 16) * T 14 6 0 =
      if (6 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  omega

theorem S_6_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 6 15 0 + sgv (6 : Fin 16) * T 15 6 0 =
      if (6 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_7_1_8 := ri_0_7_1_8 h
  have I_0_7_6_8 := ri_0_7_6_8 h
  omega

theorem S_7_7 (h : NTable16 T) :
    sgv (7 : Fin 16) * T 7 7 0 + sgv (7 : Fin 16) * T 7 7 0 =
      if (7 : Fin 16) = 7 then 2 else 0 := by
  simp only [sgv, q_7_7 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_7_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 7 8 0 + sgv (7 : Fin 16) * T 8 7 0 =
      if (7 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_7_8 h, E, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  omega

theorem S_7_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 7 9 0 + sgv (7 : Fin 16) * T 9 7 0 =
      if (7 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_6_8 := ri_0_1_6_8 h
  have I_0_1_7_8 := ri_0_1_7_8 h
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  omega

theorem S_7_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 7 10 0 + sgv (7 : Fin 16) * T 10 7 0 =
      if (7 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_5_8 := ri_0_2_5_8 h
  have I_0_2_7_8 := ri_0_2_7_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  omega

theorem S_7_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 7 11 0 + sgv (7 : Fin 16) * T 11 7 0 =
      if (7 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_4_8 := ri_0_3_4_8 h
  have I_0_3_7_8 := ri_0_3_7_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  omega

theorem S_7_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 7 12 0 + sgv (7 : Fin 16) * T 12 7 0 =
      if (7 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_4_3_8 := ri_0_4_3_8 h
  have I_0_4_7_8 := ri_0_4_7_8 h
  omega

theorem S_7_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 7 13 0 + sgv (7 : Fin 16) * T 13 7 0 =
      if (7 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_5_2_8 := ri_0_5_2_8 h
  have I_0_5_7_8 := ri_0_5_7_8 h
  omega

theorem S_7_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 7 14 0 + sgv (7 : Fin 16) * T 14 7 0 =
      if (7 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_6_1_8 := ri_0_6_1_8 h
  have I_0_6_7_8 := ri_0_6_7_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  omega

theorem S_7_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 7 15 0 + sgv (7 : Fin 16) * T 15 7 0 =
      if (7 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  omega

theorem S_8_8 (h : NTable16 T) :
    sgv (8 : Fin 16) * T 8 8 0 + sgv (8 : Fin 16) * T 8 8 0 =
      if (8 : Fin 16) = 8 then 2 else 0 := by
  simp only [sgv, q_8_8 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  all_goals norm_num

theorem S_8_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 8 9 0 + sgv (8 : Fin 16) * T 9 8 0 =
      if (8 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  omega

theorem S_8_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 8 10 0 + sgv (8 : Fin 16) * T 10 8 0 =
      if (8 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  omega

theorem S_8_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 8 11 0 + sgv (8 : Fin 16) * T 11 8 0 =
      if (8 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  omega

theorem S_8_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 8 12 0 + sgv (8 : Fin 16) * T 12 8 0 =
      if (8 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  omega

theorem S_8_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 8 13 0 + sgv (8 : Fin 16) * T 13 8 0 =
      if (8 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_8_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 8 14 0 + sgv (8 : Fin 16) * T 14 8 0 =
      if (8 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_8_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 8 15 0 + sgv (8 : Fin 16) * T 15 8 0 =
      if (8 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_9_9 (h : NTable16 T) :
    sgv (9 : Fin 16) * T 9 9 0 + sgv (9 : Fin 16) * T 9 9 0 =
      if (9 : Fin 16) = 9 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_0_8 := ri_0_1_0_8 h
  have I_0_1_1_8 := ri_0_1_1_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  omega

theorem S_9_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 9 10 0 + sgv (9 : Fin 16) * T 10 9 0 =
      if (9 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_2_8 := ri_0_1_2_8 h
  have I_0_1_3_8 := ri_0_1_3_8 h
  have I_0_2_1_8 := ri_0_2_1_8 h
  have I_0_2_3_8 := ri_0_2_3_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_2_0_8 := ri_1_2_0_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  omega

theorem S_9_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 9 11 0 + sgv (9 : Fin 16) * T 11 9 0 =
      if (9 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_2_8 := ri_0_1_2_8 h
  have I_0_1_3_8 := ri_0_1_3_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_3_1_8 := ri_0_3_1_8 h
  have I_0_3_2_8 := ri_0_3_2_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_3_0_8 := ri_1_3_0_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  omega

theorem S_9_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 9 12 0 + sgv (9 : Fin 16) * T 12 9 0 =
      if (9 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_4_8 := ri_0_1_4_8 h
  have I_0_1_5_8 := ri_0_1_5_8 h
  have I_0_4_1_8 := ri_0_4_1_8 h
  have I_0_4_5_8 := ri_0_4_5_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_4_0_8 := ri_1_4_0_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  omega

theorem S_9_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 9 13 0 + sgv (9 : Fin 16) * T 13 9 0 =
      if (9 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_4_8 := ri_0_1_4_8 h
  have I_0_1_5_8 := ri_0_1_5_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_5_1_8 := ri_0_5_1_8 h
  have I_0_5_4_8 := ri_0_5_4_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_5_0_8 := ri_1_5_0_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_9_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 9 14 0 + sgv (9 : Fin 16) * T 14 9 0 =
      if (9 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_6_8 := ri_0_1_6_8 h
  have I_0_1_7_8 := ri_0_1_7_8 h
  have I_0_1_8_8 := ri_0_1_8_8 h
  have I_0_6_1_8 := ri_0_6_1_8 h
  have I_0_6_7_8 := ri_0_6_7_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_6_0_8 := ri_1_6_0_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_9_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 9 15 0 + sgv (9 : Fin 16) * T 15 9 0 =
      if (9 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_1_6_8 := ri_0_1_6_8 h
  have I_0_1_7_8 := ri_0_1_7_8 h
  have I_0_7_1_8 := ri_0_7_1_8 h
  have I_0_7_6_8 := ri_0_7_6_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  have I_1_1_0_8 := ri_1_1_0_8 h
  have I_1_7_0_8 := ri_1_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_10_10 (h : NTable16 T) :
    sgv (10 : Fin 16) * T 10 10 0 + sgv (10 : Fin 16) * T 10 10 0 =
      if (10 : Fin 16) = 10 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_0_8 := ri_0_2_0_8 h
  have I_0_2_2_8 := ri_0_2_2_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  omega

theorem S_10_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 10 11 0 + sgv (10 : Fin 16) * T 11 10 0 =
      if (10 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_1_8 := ri_0_2_1_8 h
  have I_0_2_3_8 := ri_0_2_3_8 h
  have I_0_3_1_8 := ri_0_3_1_8 h
  have I_0_3_2_8 := ri_0_3_2_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  have I_2_3_0_8 := ri_2_3_0_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  omega

theorem S_10_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 10 12 0 + sgv (10 : Fin 16) * T 12 10 0 =
      if (10 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_4_8 := ri_0_2_4_8 h
  have I_0_2_6_8 := ri_0_2_6_8 h
  have I_0_4_2_8 := ri_0_4_2_8 h
  have I_0_4_6_8 := ri_0_4_6_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  have I_2_4_0_8 := ri_2_4_0_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  omega

theorem S_10_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 10 13 0 + sgv (10 : Fin 16) * T 13 10 0 =
      if (10 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_5_8 := ri_0_2_5_8 h
  have I_0_2_7_8 := ri_0_2_7_8 h
  have I_0_5_2_8 := ri_0_5_2_8 h
  have I_0_5_7_8 := ri_0_5_7_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  have I_2_5_0_8 := ri_2_5_0_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_10_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 10 14 0 + sgv (10 : Fin 16) * T 14 10 0 =
      if (10 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_4_8 := ri_0_2_4_8 h
  have I_0_2_6_8 := ri_0_2_6_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_0_6_2_8 := ri_0_6_2_8 h
  have I_0_6_4_8 := ri_0_6_4_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  have I_2_6_0_8 := ri_2_6_0_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_10_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 10 15 0 + sgv (10 : Fin 16) * T 15 10 0 =
      if (10 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_2_5_8 := ri_0_2_5_8 h
  have I_0_2_7_8 := ri_0_2_7_8 h
  have I_0_2_8_8 := ri_0_2_8_8 h
  have I_0_7_2_8 := ri_0_7_2_8 h
  have I_0_7_5_8 := ri_0_7_5_8 h
  have I_2_2_0_8 := ri_2_2_0_8 h
  have I_2_7_0_8 := ri_2_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_11_11 (h : NTable16 T) :
    sgv (11 : Fin 16) * T 11 11 0 + sgv (11 : Fin 16) * T 11 11 0 =
      if (11 : Fin 16) = 11 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_0_8 := ri_0_3_0_8 h
  have I_0_3_3_8 := ri_0_3_3_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  omega

theorem S_11_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 11 12 0 + sgv (11 : Fin 16) * T 12 11 0 =
      if (11 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_4_8 := ri_0_3_4_8 h
  have I_0_3_7_8 := ri_0_3_7_8 h
  have I_0_4_3_8 := ri_0_4_3_8 h
  have I_0_4_7_8 := ri_0_4_7_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  have I_3_4_0_8 := ri_3_4_0_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  omega

theorem S_11_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 11 13 0 + sgv (11 : Fin 16) * T 13 11 0 =
      if (11 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_5_8 := ri_0_3_5_8 h
  have I_0_3_6_8 := ri_0_3_6_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_0_5_3_8 := ri_0_5_3_8 h
  have I_0_5_6_8 := ri_0_5_6_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  have I_3_5_0_8 := ri_3_5_0_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_11_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 11 14 0 + sgv (11 : Fin 16) * T 14 11 0 =
      if (11 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_5_8 := ri_0_3_5_8 h
  have I_0_3_6_8 := ri_0_3_6_8 h
  have I_0_6_3_8 := ri_0_6_3_8 h
  have I_0_6_5_8 := ri_0_6_5_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  have I_3_6_0_8 := ri_3_6_0_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_11_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 11 15 0 + sgv (11 : Fin 16) * T 15 11 0 =
      if (11 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_3_4_8 := ri_0_3_4_8 h
  have I_0_3_7_8 := ri_0_3_7_8 h
  have I_0_3_8_8 := ri_0_3_8_8 h
  have I_0_7_3_8 := ri_0_7_3_8 h
  have I_0_7_4_8 := ri_0_7_4_8 h
  have I_3_3_0_8 := ri_3_3_0_8 h
  have I_3_7_0_8 := ri_3_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_12_12 (h : NTable16 T) :
    sgv (12 : Fin 16) * T 12 12 0 + sgv (12 : Fin 16) * T 12 12 0 =
      if (12 : Fin 16) = 12 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_0_8 := ri_0_4_0_8 h
  have I_0_4_4_8 := ri_0_4_4_8 h
  have I_0_4_8_8 := ri_0_4_8_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  omega

theorem S_12_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 12 13 0 + sgv (12 : Fin 16) * T 13 12 0 =
      if (12 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_1_8 := ri_0_4_1_8 h
  have I_0_4_5_8 := ri_0_4_5_8 h
  have I_0_5_1_8 := ri_0_5_1_8 h
  have I_0_5_4_8 := ri_0_5_4_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  have I_4_5_0_8 := ri_4_5_0_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_12_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 12 14 0 + sgv (12 : Fin 16) * T 14 12 0 =
      if (12 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_2_8 := ri_0_4_2_8 h
  have I_0_4_6_8 := ri_0_4_6_8 h
  have I_0_6_2_8 := ri_0_6_2_8 h
  have I_0_6_4_8 := ri_0_6_4_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  have I_4_6_0_8 := ri_4_6_0_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_12_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 12 15 0 + sgv (12 : Fin 16) * T 15 12 0 =
      if (12 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_4_3_8 := ri_0_4_3_8 h
  have I_0_4_7_8 := ri_0_4_7_8 h
  have I_0_7_3_8 := ri_0_7_3_8 h
  have I_0_7_4_8 := ri_0_7_4_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  have I_4_4_0_8 := ri_4_4_0_8 h
  have I_4_7_0_8 := ri_4_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_13_13 (h : NTable16 T) :
    sgv (13 : Fin 16) * T 13 13 0 + sgv (13 : Fin 16) * T 13 13 0 =
      if (13 : Fin 16) = 13 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_0_8 := ri_0_5_0_8 h
  have I_0_5_5_8 := ri_0_5_5_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  omega

theorem S_13_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 13 14 0 + sgv (13 : Fin 16) * T 14 13 0 =
      if (13 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_3_8 := ri_0_5_3_8 h
  have I_0_5_6_8 := ri_0_5_6_8 h
  have I_0_5_8_8 := ri_0_5_8_8 h
  have I_0_6_3_8 := ri_0_6_3_8 h
  have I_0_6_5_8 := ri_0_6_5_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  have I_5_6_0_8 := ri_5_6_0_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_13_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 13 15 0 + sgv (13 : Fin 16) * T 15 13 0 =
      if (13 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_5_2_8 := ri_0_5_2_8 h
  have I_0_5_7_8 := ri_0_5_7_8 h
  have I_0_7_2_8 := ri_0_7_2_8 h
  have I_0_7_5_8 := ri_0_7_5_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  have I_5_5_0_8 := ri_5_5_0_8 h
  have I_5_7_0_8 := ri_5_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_14_14 (h : NTable16 T) :
    sgv (14 : Fin 16) * T 14 14 0 + sgv (14 : Fin 16) * T 14 14 0 =
      if (14 : Fin 16) = 14 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_0_8 := ri_0_6_0_8 h
  have I_0_6_6_8 := ri_0_6_6_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  omega

theorem S_14_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 14 15 0 + sgv (14 : Fin 16) * T 15 14 0 =
      if (14 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_6_1_8 := ri_0_6_1_8 h
  have I_0_6_7_8 := ri_0_6_7_8 h
  have I_0_6_8_8 := ri_0_6_8_8 h
  have I_0_7_1_8 := ri_0_7_1_8 h
  have I_0_7_6_8 := ri_0_7_6_8 h
  have I_6_6_0_8 := ri_6_6_0_8 h
  have I_6_7_0_8 := ri_6_7_0_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_15_15 (h : NTable16 T) :
    sgv (15 : Fin 16) * T 15 15 0 + sgv (15 : Fin 16) * T 15 15 0 =
      if (15 : Fin 16) = 15 then 2 else 0 := by
  simp only [sgv, Fin.isValue,
    Fin.reduceEq, ↓reduceIte]
  have I_0_7_0_8 := ri_0_7_0_8 h
  have I_0_7_7_8 := ri_0_7_7_8 h
  have I_0_7_8_8 := ri_0_7_8_8 h
  have I_7_7_0_8 := ri_7_7_0_8 h
  omega

theorem S_le (h : NTable16 T) (i j : Fin 16) (hij : i ≤ j) :
    sgv j * T i j 0 + sgv i * T j i 0 = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j
  exacts [S_0_0 h,
    S_0_1 h,
    S_0_2 h,
    S_0_3 h,
    S_0_4 h,
    S_0_5 h,
    S_0_6 h,
    S_0_7 h,
    S_0_8 h,
    S_0_9 h,
    S_0_10 h,
    S_0_11 h,
    S_0_12 h,
    S_0_13 h,
    S_0_14 h,
    S_0_15 h,
    absurd hij (by decide),
    S_1_1 h,
    S_1_2 h,
    S_1_3 h,
    S_1_4 h,
    S_1_5 h,
    S_1_6 h,
    S_1_7 h,
    S_1_8 h,
    S_1_9 h,
    S_1_10 h,
    S_1_11 h,
    S_1_12 h,
    S_1_13 h,
    S_1_14 h,
    S_1_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    S_2_2 h,
    S_2_3 h,
    S_2_4 h,
    S_2_5 h,
    S_2_6 h,
    S_2_7 h,
    S_2_8 h,
    S_2_9 h,
    S_2_10 h,
    S_2_11 h,
    S_2_12 h,
    S_2_13 h,
    S_2_14 h,
    S_2_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_3_3 h,
    S_3_4 h,
    S_3_5 h,
    S_3_6 h,
    S_3_7 h,
    S_3_8 h,
    S_3_9 h,
    S_3_10 h,
    S_3_11 h,
    S_3_12 h,
    S_3_13 h,
    S_3_14 h,
    S_3_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_4_4 h,
    S_4_5 h,
    S_4_6 h,
    S_4_7 h,
    S_4_8 h,
    S_4_9 h,
    S_4_10 h,
    S_4_11 h,
    S_4_12 h,
    S_4_13 h,
    S_4_14 h,
    S_4_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_5_5 h,
    S_5_6 h,
    S_5_7 h,
    S_5_8 h,
    S_5_9 h,
    S_5_10 h,
    S_5_11 h,
    S_5_12 h,
    S_5_13 h,
    S_5_14 h,
    S_5_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_6_6 h,
    S_6_7 h,
    S_6_8 h,
    S_6_9 h,
    S_6_10 h,
    S_6_11 h,
    S_6_12 h,
    S_6_13 h,
    S_6_14 h,
    S_6_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_7_7 h,
    S_7_8 h,
    S_7_9 h,
    S_7_10 h,
    S_7_11 h,
    S_7_12 h,
    S_7_13 h,
    S_7_14 h,
    S_7_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_8_8 h,
    S_8_9 h,
    S_8_10 h,
    S_8_11 h,
    S_8_12 h,
    S_8_13 h,
    S_8_14 h,
    S_8_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_9_9 h,
    S_9_10 h,
    S_9_11 h,
    S_9_12 h,
    S_9_13 h,
    S_9_14 h,
    S_9_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_10_10 h,
    S_10_11 h,
    S_10_12 h,
    S_10_13 h,
    S_10_14 h,
    S_10_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_11_11 h,
    S_11_12 h,
    S_11_13 h,
    S_11_14 h,
    S_11_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_12_12 h,
    S_12_13 h,
    S_12_14 h,
    S_12_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_13_13 h,
    S_13_14 h,
    S_13_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_14_14 h,
    S_14_15 h,
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    absurd hij (by decide),
    S_15_15 h]

theorem S_all (h : NTable16 T) (i j : Fin 16) :
    sgv j * T i j 0 + sgv i * T j i 0 = if i = j then 2 else 0 := by
  rcases le_total i j with hij | hij
  · exact S_le h i j hij
  · have := S_le h j i hij
    rw [add_comm] at this
    rw [this]
    by_cases e : i = j
    · subst e; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]

end SSNorm

open RET.Convergence.TheDoublingProductIsForcedByItsNormReading (NormDemands sgv Qf Qf_tm
  Qf_eq_sumsq Setting)

theorem coS_conj (x : SS) : coS (conj x) = fun k => sgv k * coS x k := by
  funext k
  fin_cases k <;> simp [coS, sgv, RET.Convergence.TheGluingFloorHoldsForEveryPair.cd_conj_re,
    RET.Convergence.TheGluingFloorHoldsForEveryPair.cd_conj_im,
    RET.Convergence.TheGluingFloorHoldsForEveryPair.int_conj]

theorem conj_ell_SS : conj (⟨0, oneOO⟩ : SS) = -⟨0, oneOO⟩ := by decide

/-- **F — the new unit squares to the half-turn**, from the norm demands on `SS`. -/
theorem norm_forces_half_turn_SS {mul : SS → SS → SS} (h : NormDemands oneOO rcS ambS mul) :
    mul ⟨0, oneOO⟩ ⟨0, oneOO⟩ = ⟨-oneOO, 0⟩ := by
  have hl := h.lift
  have hn : mul ⟨0, oneOO⟩ (-⟨0, oneOO⟩) = -mul ⟨0, oneOO⟩ ⟨0, oneOO⟩ :=
    map_neg (AddMonoidHom.mk' (mul ⟨0, oneOO⟩) (h.add_right ⟨0, oneOO⟩)) _
  rw [conj_ell_SS, hn] at hl
  have : mul ⟨0, oneOO⟩ ⟨0, oneOO⟩ = -⟨oneOO, 0⟩ := by rw [← hl]; simp
  rw [this]; decide

theorem ntable_of_SS {mul : SS → SS → SS} (h : NormDemands oneOO rcS ambS mul) :
    SSNorm.NTable16 (tableOf16 mul) := by
  have key : ∀ u v, tm (tableOf16 mul) u v = coS (mul (ofCoS u) (ofCoS v)) := by
    intro u v
    rw [expand coS ofCoS ofCoS_coS mul h.add_left h.add_right, coS_ofCoS, coS_ofCoS]
    rfl
  have hq : ∀ x, Qf (tableOf16 mul) (coS x) = rcS (mul x (conj x)) := by
    intro x
    have e := expand coS ofCoS ofCoS_coS mul h.add_left h.add_right x (conj x)
    have hr : rcS (mul x (conj x)) = coS (mul x (conj x)) 0 := rfl
    rw [hr, e, coS_conj, Qf_tm]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hr := h.reading (ofCoS u) (ofCoS v)
    rw [← hq, ← hq, ← hq, coS_ofCoS, coS_ofCoS, ← key] at hr
    exact hr
  · intro j
    show coS (mul (ofCoS (E 0)) (ofCoS (E j))) = E j
    rw [eS_zero, h.unit_left, coS_ofCoS]
  · intro i
    show coS (mul (ofCoS (E i)) (ofCoS (E 0))) = E i
    rw [eS_zero, h.unit_right, coS_ofCoS]
  · intro i j hi hj
    show coS (mul (ofCoS (E i)) (ofCoS (E j))) = coS (ofCoS (E i) * ofCoS (E j))
    rw [eS_lo i hi, eS_lo j hj, h.old_half, cd_old_half]
  · intro i hi
    show coS (mul (ofCoS (E i)) (ofCoS (E 8))) = coS (ofCoS (E i) * ofCoS (E 8))
    rw [eS_lo i hi, eS_eight, h.copy, cd_copy oneOO oneOO_mul]
  · show coS (mul (ofCoS (E 8)) (ofCoS (E 8))) = coS (ofCoS (E 8) * ofCoS (E 8))
    rw [eS_eight, norm_forces_half_turn_SS h, cd_half_turn oneOO oneOO_mul conj_oneOO]

/-- **F — the norm demands on `SS` give the setting of
`TheDoublingProductIsForcedByItsNormReading`**: the real coordinate of a passage composed with its
reversal is the sum of the squares of its coordinates. -/
theorem setting_SS {mul : SS → SS → SS} (h : NormDemands oneOO rcS ambS mul) :
    Setting coS ofCoS mul conj (⟨oneOO, 0⟩ : SS) := by
  have hT := ntable_of_SS h
  have hq : ∀ x, Qf (tableOf16 mul) (coS x) = rcS (mul x (conj x)) := by
    intro x
    have e := expand coS ofCoS ofCoS_coS mul h.add_left h.add_right x (conj x)
    have hr : rcS (mul x (conj x)) = coS (mul x (conj x)) 0 := rfl
    rw [hr, e, coS_conj, Qf_tm]
    rfl
  refine ⟨ofCoS_coS, coS_ofCoS, h.add_left, h.add_right, by decide, h.unit_left, h.unit_right,
    coS_conj, ?_, fun x y => h.reading x y, ?_⟩
  · intro x k hk
    rw [h.real x]
    generalize rcS (mul x (conj x)) = r
    fin_cases k
    · exact absurd rfl hk
    all_goals rfl
  · intro x
    show rcS (mul x (conj x)) = _
    rw [← hq, Qf_eq_sumsq _ (SSNorm.S_all hT)]

/-- **F — crossing the new unit reverses what crosses**, from the norm demands on `SS`. -/
theorem norm_forces_reversal_SS {mul : SS → SS → SS} (h : NormDemands oneOO rcS ambS mul)
    (a : OO) : mul ⟨0, oneOO⟩ ⟨a, 0⟩ = ⟨0, conj a⟩ := by
  have s := setting_SS h
  have hE : coS (⟨0, oneOO⟩ : SS) = E 8 := by decide
  have hpx : RET.Convergence.TheDoublingProductIsForcedByItsNormReading.ip coS (⟨0, oneOO⟩ : SS)
      (⟨a, 0⟩ - coS ⟨a, 0⟩ 0 • (⟨oneOO, 0⟩ : SS)) = 0 := by
    simp only [RET.Convergence.TheDoublingProductIsForcedByItsNormReading.ip, hE, map_sub,
      map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [coS]
  rw [s.crossing_reverses _ _ (by rw [hE]; decide) hpx]
  have hc : conj (⟨a, 0⟩ : SS) = ⟨conj a, 0⟩ := by
    ext <;> simp [RET.Convergence.TheGluingFloorHoldsForEveryPair.cd_conj_re,
      RET.Convergence.TheGluingFloorHoldsForEveryPair.cd_conj_im]
  rw [hc, h.copy]

/-- **F — the norm route reaches the same wall.** No product on `SS = CD OO` meets the norm demands
(additive, unital, the old half multiplying as `OO`, the new half the copy, a passage composed with
its reversal landing at the ambient and being a reading, the new unit composed with its reversal the
unit): they would give the demands and both floors. -/
theorem no_norm_reading_past_the_break (mul : SS → SS → SS) :
    ¬ NormDemands oneOO rcS ambS mul := fun h =>
  the_floor_cannot_be_kept_past_the_break mul
    ⟨h.add_left, h.add_right, h.unit_left, h.unit_right, h.old_half, h.copy,
      norm_forces_half_turn_SS h, norm_forces_reversal_SS h⟩
    (setting_SS h).left_floor (setting_SS h).right_floor

/-! ## §5 — capstone -/

/-- **F (capstone) — the doubling cannot keep the floor past the break.**

(i) For a product on `SS` meeting the demands and both floors, the right-floor defect at
`x = ⟨e₁, e₂⟩`, `y = ⟨eL, 0⟩` is `−⟨0, associator e₁ e₂ eL⟩`, so `associator e₁ e₂ eL = 0`.
(ii) No product on `SS` meets the demands and both floors.
(iii) No product on `SS` meets the norm demands. -/
theorem the_doubling_cannot_keep_the_floor_past_the_break :
    (∀ mul : SS → SS → SS, Demands oneOO mul → LeftFloor mul → RightFloor mul →
      mul (mul ⟨eL, 0⟩ ⟨e1, e2⟩) ⟨e1, e2⟩ - mul ⟨eL, 0⟩ (mul ⟨e1, e2⟩ ⟨e1, e2⟩) =
        -⟨0, octAssociator e1 e2 eL⟩ ∧ octAssociator e1 e2 eL = 0) ∧
    (¬ ∃ mul : SS → SS → SS, Demands oneOO mul ∧ LeftFloor mul ∧ RightFloor mul) ∧
    (¬ ∃ mul : SS → SS → SS, NormDemands oneOO rcS ambS mul) :=
  ⟨fun mul hd hl hr => ⟨the_floor_defect_is_the_old_associator mul hd hl hr,
      the_kept_floor_forces_the_old_level_to_associate mul hd hl hr⟩,
    fun ⟨mul, hd, hl, hr⟩ => the_floor_cannot_be_kept_past_the_break mul hd hl hr,
    fun ⟨mul, h⟩ => no_norm_reading_past_the_break mul h⟩

#print axioms SSTable.forced_lhs
#print axioms SSTable.forced_rhs
#print axioms table16_of
#print axioms the_floor_defect_is_the_old_associator
#print axioms the_kept_floor_forces_the_old_level_to_associate
#print axioms the_floor_cannot_be_kept_past_the_break
#print axioms setting_SS
#print axioms norm_forces_half_turn_SS
#print axioms norm_forces_reversal_SS
#print axioms no_norm_reading_past_the_break
#print axioms the_doubling_cannot_keep_the_floor_past_the_break

end RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak
