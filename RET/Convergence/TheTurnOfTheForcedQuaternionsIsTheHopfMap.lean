/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTurnOfTheForcedQuaternionsIsTheHopfMap — over the reals the doubling product on `CD (CD ℝ)` is
  forced, and the turn of the radial mediator sends the unit passages onto the unit directions with
  the previous level's unit circle as fiber

## §1 — the product is forced over the reals

`QR = CD (CD ℝ)` with the shipped doubling product and reversal (the trivial reversal on `ℝ` is the
shipped `ThePositionsAreTheAnticommutingUnits.realStarConj`). Over `ℝ` additivity does not give
real scaling, so the product is also required to be real bilinear (`RealBilinear`); then it is its
table (`expandR`). The demands of `TheDoublingProductIsForced` (at `A = CD ℝ`, unit `oneCR`) fix 11
of the 16 basis products; the left floor, read at `x = eₚ + e_q`, `y = eᵣ`, coordinate `k`
(`HRTable.leftCR`), fixes the remaining 20 coordinates, each by a `linear_combination` with rational
polynomial coefficients (`HRTable.table4R_forced`; the table is the integer table `cdT4` read over
`ℝ`, `cd_tableR`). Hence **`the_product_is_forced_HR`**.

## §2 — the unit passages and the directions

`N q = (q·conj q).re.re` is the sum of the four squares (`N_eq`); **a passage composed with its
reversal is real**, `q·conj q = ⟨⟨N q, 0⟩, 0⟩` (`mul_conj_real`); `N (q·r) = N q · N r` (`N_mul`).
`S3 = {q | N q = 1}` are **the unit passages**; `S2 = {p | p.re.re = 0 ∧ N p = 1}` are **the unit
directions the reversal negates** (`conj_pure`). `QR` associates (`mul_assocR`) and the reversal
reverses products (`conj_mulR`).

## §3 — the turn

**The turn** `turn q x = (q·x)·conj q`: forward through `q` and back through its reversal. For
`q ∈ S3` it keeps the pure part pure and keeps `N` (`turn_pure`, `turn_N`); turns compose,
`turn (q·r) = turn q ∘ turn r` (`turn_mul`).

## §4 — the turn of the radial mediator

`hopf q = turn q iR`, with `iR = ⟨⟨0, 1⟩, 0⟩` **the radial mediator**, the first doubling's new
unit; its coordinates are `(q₀² + q₁² − q₂² − q₃², 2q₀q₃ + 2q₁q₂, 2q₁q₃ − 2q₀q₂)` (`hopf_coords`).
It sends `S3` into `S2` (`hopf_mem`) and onto `S2` (`hopf_surjective`: `w = 1 − p·iR` has
`N w = 2(1 + p₁)` and `turn w iR = N w · p`; the second doubling's unit `jR` turns `iR` to `−iR`).
The old half `⟨c, 0⟩` is exactly what commutes with `iR` (`commutes_iR_iff`), and **the fiber is the
previous level's unit circle**: for `q, q' ∈ S3`, `hopf q = hopf q'` exactly when
`q' = q·⟨c, 0⟩` with `c.re² + c.im² = 1` (`hopf_fiber`).

## §5 — continuity

The coordinate form `hopfCoord : (Fin 4 → ℝ) → (Fin 3 → ℝ)` reads the pure coordinates of `hopf`
(`hopfCoord_eq`) and is continuous (`continuous_hopfCoord`).

## §6 — the whole-level map is the restriction

For each of the 48 whole-level elements `s`, the shipped
`TheWholeLevelsFiberOverTheDirections.hopf s`, read over `ℝ`, is `hopf` of the unit passage
`s / √(normOf s)` (`the_whole_level_map_is_the_restriction`); these land on the six signed axes,
with the previous level as fiber over the first (`the_whole_level_lands_on_the_axes`, from the
shipped `hopf_lands_on_a_signed_axis`, `fiber_iff_previous_level`).

## §7 — capstone

`the_turn_is_the_hopf_map` assembles §1–§6.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDoublingProductIsForced
import RET.Convergence.TheProductReadsTheBody
import RET.Convergence.TheWholeLevelsFiberOverTheDirections
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.TheGluingFloorHoldsForEveryPair (cd_re_sub cd_im_sub cd_conj_re cd_conj_im)
open RET.Convergence.TheDoublingProductIsForced
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (conjR)
open RET.Convergence.TheProductReadsTheBody (castQ castQ_mul)

/-- The real quaternion carrier `QR = CD (CD ℝ)`. -/
abbrev QR := CD (CD ℝ)

/-! ## §1 — the product is forced over the reals -/

/-- The unit of the real complex rung, `⟨1, 0⟩ : CD ℝ`. -/
def oneCR : CD ℝ := ⟨1, 0⟩

theorem oneCR_mul (a : CD ℝ) : oneCR * a = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneCR]

theorem mul_oneCR (a : CD ℝ) : a * oneCR = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneCR, conjR]

theorem conj_oneCR : conj oneCR = oneCR := by
  ext <;> simp [oneCR, cd_conj_re, cd_conj_im, conjR]

/-- Real scaling on `QR`. -/
def sc (r : ℝ) (x : QR) : QR := ⟨⟨r * x.re.re, r * x.re.im⟩, ⟨r * x.im.re, r * x.im.im⟩⟩

/-- **Real bilinearity** of a product on `QR`: real scalars pass through either argument. -/
structure RealBilinear (mul : QR → QR → QR) : Prop where
  smul_left : ∀ (r : ℝ) x y, mul (sc r x) y = sc r (mul x y)
  smul_right : ∀ (r : ℝ) x y, mul x (sc r y) = sc r (mul x y)

/-- Coordinates on `QR`. -/
def coR (x : QR) : Fin 4 → ℝ := ![x.re.re, x.re.im, x.im.re, x.im.im]

/-- The element of `QR` with given coordinates. -/
def ofCoR (v : Fin 4 → ℝ) : QR := ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩

/-- The `a`-th real unit coordinate vector. -/
def ER (a : Fin 4) : Fin 4 → ℝ := Pi.single a 1

/-- The `i`-th unit element of `QR`. -/
def eR (i : Fin 4) : QR := ofCoR (ER i)

/-- The product read off a real table. -/
def tmR (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (u v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i, ∑ j, (u i * v j) • T i j

section RTable
variable (T : Fin 4 → Fin 4 → Fin 4 → ℝ)

theorem tmR_add_left (u u' v : Fin 4 → ℝ) : tmR T (u + u') v = tmR T u v + tmR T u' v := by
  simp only [tmR, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

theorem tmR_add_right (u v v' : Fin 4 → ℝ) : tmR T u (v + v') = tmR T u v + tmR T u v' := by
  simp only [tmR, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

theorem tmR_E_left (a : Fin 4) (v : Fin 4 → ℝ) : tmR T (ER a) v = ∑ j, v j • T a j := by
  unfold tmR
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [ER, hb]) (by simp)]
  simp [ER]

theorem tmR_E_right (u : Fin 4 → ℝ) (b : Fin 4) : tmR T u (ER b) = ∑ i, u i • T i b := by
  simp only [tmR, ER, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem tmR_E_E (a b : Fin 4) : tmR T (ER a) (ER b) = T a b := by
  rw [tmR_E_left]
  simp only [ER, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end RTable

/-- The table of a product on `QR`. -/
def tableR (mul : QR → QR → QR) (i j : Fin 4) : Fin 4 → ℝ := coR (mul (eR i) (eR j))

theorem coR_add (x y : QR) : coR (x + y) = coR x + coR y := by
  funext k; fin_cases k <;> rfl

theorem coR_sc (r : ℝ) (x : QR) : coR (sc r x) = r • coR x := by
  funext k; fin_cases k <;> rfl

theorem ofCoR_coR (x : QR) : ofCoR (coR x) = x := rfl

theorem coR_ofCoR (v : Fin 4 → ℝ) : coR (ofCoR v) = v := by
  funext k; fin_cases k <;> rfl

theorem coR_0 (x : QR) : coR x 0 = x.re.re := rfl
theorem coR_1 (x : QR) : coR x 1 = x.re.im := rfl
theorem coR_2 (x : QR) : coR x 2 = x.im.re := rfl
theorem coR_3 (x : QR) : coR x 3 = x.im.im := rfl

theorem decompR (x : QR) :
    x = sc x.re.re (eR 0) + sc x.re.im (eR 1) + sc x.im.re (eR 2) + sc x.im.im (eR 3) := by
  apply CD.ext <;> apply CD.ext <;> simp [sc, eR, ofCoR, ER]

/-- **F — a real-bilinear additive product is its table.** -/
theorem expandR {mul : QR → QR → QR} (hl : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (hr : ∀ x y z, mul x (y + z) = mul x y + mul x z) (hb : RealBilinear mul) (x y : QR) :
    coR (mul x y) = tmR (tableR mul) (coR x) (coR y) := by
  conv_lhs => rw [decompR x, decompR y]
  simp only [hl, hr, hb.smul_left, hb.smul_right, coR_add, coR_sc]
  simp only [tmR, tableR, Fin.sum_univ_four, coR_0, coR_1, coR_2, coR_3, smul_smul]

namespace HRTable

/-- What the demands, real bilinearity and the left floor say about a real table on `Fin 4`. -/
structure Table4R (T : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  left : ∀ u v, tmR T (tmR T u u) v = tmR T u (tmR T u v)
  row0 : ∀ j, T 0 j = ER j
  col0 : ∀ i, T i 0 = ER i
  old : ∀ i j : Fin 4, i.val < 2 → j.val < 2 → T i j = fun k => (cdT4 i j k : ℝ)
  copy : ∀ i : Fin 4, i.val < 2 → T i 2 = fun k => (cdT4 i 2 k : ℝ)
  rev : ∀ j : Fin 4, j.val < 2 → T 2 j = fun k => (cdT4 2 j k : ℝ)
  half : T 2 2 = fun k => (cdT4 2 2 k : ℝ)

variable {T : Fin 4 → Fin 4 → Fin 4 → ℝ}

theorem leftCR (h : Table4R T) (p q r k : Fin 4) :
    (T p p 0 + T p q 0 + T q p 0 + T q q 0) * T 0 r k +
      (T p p 1 + T p q 1 + T q p 1 + T q q 1) * T 1 r k +
      (T p p 2 + T p q 2 + T q p 2 + T q q 2) * T 2 r k +
      (T p p 3 + T p q 3 + T q p 3 + T q q 3) * T 3 r k =
    (T p 0 k + T q 0 k) * (T p r 0 + T q r 0) + (T p 1 k + T q 1 k) * (T p r 1 + T q r 1) +
      (T p 2 k + T q 2 k) * (T p r 2 + T q r 2) + (T p 3 k + T q 3 k) * (T p r 3 + T q r 3) := by
  have H := h.left (ER p + ER q) (ER r)
  simp only [tmR_add_left, tmR_add_right, tmR_E_E] at H
  have H2 := congrFun H k
  simp only [tmR_E_right, tmR_E_left, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at H2
  linear_combination H2

theorem a_0_0_0 (h : Table4R T) : T 0 0 0 = 1 :=
  by rw [h.row0]; simp [ER]

theorem a_0_0_1 (h : Table4R T) : T 0 0 1 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_0_2 (h : Table4R T) : T 0 0 2 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_0_3 (h : Table4R T) : T 0 0 3 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_1_0 (h : Table4R T) : T 0 1 0 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_1_1 (h : Table4R T) : T 0 1 1 = 1 :=
  by rw [h.row0]; simp [ER]

theorem a_0_1_2 (h : Table4R T) : T 0 1 2 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_1_3 (h : Table4R T) : T 0 1 3 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_2_0 (h : Table4R T) : T 0 2 0 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_2_1 (h : Table4R T) : T 0 2 1 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_2_2 (h : Table4R T) : T 0 2 2 = 1 :=
  by rw [h.row0]; simp [ER]

theorem a_0_2_3 (h : Table4R T) : T 0 2 3 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_3_0 (h : Table4R T) : T 0 3 0 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_3_1 (h : Table4R T) : T 0 3 1 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_3_2 (h : Table4R T) : T 0 3 2 = 0 :=
  by rw [h.row0]; simp [ER]

theorem a_0_3_3 (h : Table4R T) : T 0 3 3 = 1 :=
  by rw [h.row0]; simp [ER]

theorem a_1_0_0 (h : Table4R T) : T 1 0 0 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_1_0_1 (h : Table4R T) : T 1 0 1 = 1 :=
  by rw [h.col0]; simp [ER]

theorem a_1_0_2 (h : Table4R T) : T 1 0 2 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_1_0_3 (h : Table4R T) : T 1 0 3 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_1_1_0 (h : Table4R T) : T 1 1 0 = -1 := by
  rw [h.old 1 1 (by decide) (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 1 0 = -1 by decide)

theorem a_1_1_1 (h : Table4R T) : T 1 1 1 = 0 := by
  rw [h.old 1 1 (by decide) (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 1 1 = 0 by decide)

theorem a_1_1_2 (h : Table4R T) : T 1 1 2 = 0 := by
  rw [h.old 1 1 (by decide) (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 1 2 = 0 by decide)

theorem a_1_1_3 (h : Table4R T) : T 1 1 3 = 0 := by
  rw [h.old 1 1 (by decide) (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 1 3 = 0 by decide)

theorem a_1_2_0 (h : Table4R T) : T 1 2 0 = 0 := by
  rw [h.copy 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 2 0 = 0 by decide)

theorem a_1_2_1 (h : Table4R T) : T 1 2 1 = 0 := by
  rw [h.copy 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 2 1 = 0 by decide)

theorem a_1_2_2 (h : Table4R T) : T 1 2 2 = 0 := by
  rw [h.copy 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 2 2 = 0 by decide)

theorem a_1_2_3 (h : Table4R T) : T 1 2 3 = 1 := by
  rw [h.copy 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 1 2 3 = 1 by decide)

theorem a_2_0_0 (h : Table4R T) : T 2 0 0 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_2_0_1 (h : Table4R T) : T 2 0 1 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_2_0_2 (h : Table4R T) : T 2 0 2 = 1 :=
  by rw [h.col0]; simp [ER]

theorem a_2_0_3 (h : Table4R T) : T 2 0 3 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_2_1_0 (h : Table4R T) : T 2 1 0 = 0 := by
  rw [h.rev 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 2 1 0 = 0 by decide)

theorem a_2_1_1 (h : Table4R T) : T 2 1 1 = 0 := by
  rw [h.rev 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 2 1 1 = 0 by decide)

theorem a_2_1_2 (h : Table4R T) : T 2 1 2 = 0 := by
  rw [h.rev 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 2 1 2 = 0 by decide)

theorem a_2_1_3 (h : Table4R T) : T 2 1 3 = -1 := by
  rw [h.rev 1 (by decide)]; beta_reduce
  exact_mod_cast (show cdT4 2 1 3 = -1 by decide)

theorem a_2_2_0 (h : Table4R T) : T 2 2 0 = -1 := by
  rw [h.half]; beta_reduce
  exact_mod_cast (show cdT4 2 2 0 = -1 by decide)

theorem a_2_2_1 (h : Table4R T) : T 2 2 1 = 0 := by
  rw [h.half]; beta_reduce
  exact_mod_cast (show cdT4 2 2 1 = 0 by decide)

theorem a_2_2_2 (h : Table4R T) : T 2 2 2 = 0 := by
  rw [h.half]; beta_reduce
  exact_mod_cast (show cdT4 2 2 2 = 0 by decide)

theorem a_2_2_3 (h : Table4R T) : T 2 2 3 = 0 := by
  rw [h.half]; beta_reduce
  exact_mod_cast (show cdT4 2 2 3 = 0 by decide)

theorem a_3_0_0 (h : Table4R T) : T 3 0 0 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_3_0_1 (h : Table4R T) : T 3 0 1 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_3_0_2 (h : Table4R T) : T 3 0 2 = 0 :=
  by rw [h.col0]; simp [ER]

theorem a_3_0_3 (h : Table4R T) : T 3 0 3 = 1 :=
  by rw [h.col0]; simp [ER]

theorem a_1_3_0 (h : Table4R T) : T 1 3 0 = 0 := by
  have I0 := leftCR h 0 1 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_0 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_1_3_1 (h : Table4R T) : T 1 3 1 = 0 := by
  have I0 := leftCR h 0 1 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_1 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_1 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_1_3_2 (h : Table4R T) : T 1 3 2 = -1 := by
  have I0 := leftCR h 0 1 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_2 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_2 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_1_3_3 (h : Table4R T) : T 1 3 3 = 0 := by
  have I0 := leftCR h 0 1 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_3 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_3 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_2_3_0 (h : Table4R T) : T 2 3 0 = 0 := by
  have I0 := leftCR h 0 2 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_1_1_0 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination ((1 : ℝ)) * I0

theorem a_2_3_1 (h : Table4R T) : T 2 3 1 = 1 := by
  have I0 := leftCR h 0 2 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_1 h, a_1_1_1 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination ((1 : ℝ)) * I0

theorem a_2_3_2 (h : Table4R T) : T 2 3 2 = 0 := by
  have I0 := leftCR h 0 2 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_2 h, a_1_1_2 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination ((1 : ℝ)) * I0

theorem a_2_3_3 (h : Table4R T) : T 2 3 3 = 0 := by
  have I0 := leftCR h 0 2 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_3 h, a_1_1_3 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination ((1 : ℝ)) * I0

theorem a_3_1_0 (h : Table4R T) : T 3 1 0 = 0 := by
  have I0 := leftCR h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I0
  have I1 := leftCR h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I1
  have I2 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I2
  have I3 := leftCR h 1 3 1 1
  simp only [a_0_1_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_1 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_1 h, a_3_0_1 h] at I3
  have I4 := leftCR h 2 3 1 2
  simp only [a_0_1_2 h, a_1_1_2 h, a_2_0_2 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h,
      a_2_2_0 h, a_2_2_1 h, a_2_2_2 h, a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h,
      a_3_0_2 h] at I4
  linear_combination ((1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1 + ((-1 / 2 : ℝ)) * I2 +
      ((-1 / 2 : ℝ)) * I3 + ((-1 / 2 : ℝ)) * I4

theorem a_3_2_0 (h : Table4R T) : T 3 2 0 = 0 := by
  have I0 := leftCR h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I0
  have I1 := leftCR h 0 3 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_2 h, a_2_2_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I1
  have I2 := leftCR h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I2
  have I3 := leftCR h 1 3 2 1
  simp only [a_0_2_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_1 h,
      a_3_0_1 h, a_3_1_0 h] at I3
  have I4 := leftCR h 2 3 2 2
  simp only [a_0_2_2 h, a_1_2_2 h, a_2_0_2 h, a_2_1_2 h, a_2_2_0 h, a_2_2_1 h, a_2_2_2 h,
      a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h, a_3_0_2 h] at I4
  linear_combination ((1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1 + ((-1 / 2 : ℝ)) * I2 +
      ((-1 / 2 : ℝ)) * I3 + ((-1 / 2 : ℝ)) * I4

theorem a_3_3_0 (h : Table4R T) : T 3 3 0 = -1 := by
  have I0 := leftCR h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I0
  have I1 := leftCR h 0 3 3 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_2 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_2 h, a_2_3_2 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I1
  have I2 := leftCR h 0 3 3 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_3 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_3 h, a_2_3_3 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I2
  have I3 := leftCR h 1 3 3 1
  simp only [a_0_3_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_1 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_3_1 h, a_3_0_1 h, a_3_1_0 h] at I3
  have I4 := leftCR h 2 3 3 2
  simp only [a_0_3_2 h, a_1_3_2 h, a_2_0_2 h, a_2_1_2 h, a_2_2_0 h, a_2_2_1 h, a_2_2_2 h,
      a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h, a_3_0_2 h, a_3_2_0 h] at I4
  linear_combination ((1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1 + ((-1 / 2 : ℝ)) * I2 +
      ((-1 / 2 : ℝ)) * I3 + ((-1 / 2 : ℝ)) * I4

theorem a_3_3_3 (h : Table4R T) : T 3 3 3 = 0 := by
  have I0 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h] at I0
  have I1 := leftCR h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h] at I1
  have I2 := leftCR h 1 3 2 3
  simp only [a_0_2_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h] at I2
  have I3 := leftCR h 2 3 1 3
  simp only [a_0_1_3 h, a_1_1_3 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h,
      a_2_2_0 h, a_2_2_1 h, a_2_2_2 h, a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h] at I3
  linear_combination ((-1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1 + ((-1 / 2 : ℝ)) * I2 +
      ((1 / 2 : ℝ)) * I3

theorem a_3_1_1 (h : Table4R T) : T 3 1 1 = 0 := by
  have I0 := leftCR h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I0
  have I1 := leftCR h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h, a_3_3_3 h] at I1
  have I2 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h, a_3_3_3 h] at I2
  have I3 := leftCR h 0 3 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_0 h, a_2_2_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I3
  have I4 := leftCR h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I4
  have I5 := leftCR h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I5
  have I6 := leftCR h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_3_0 h, a_3_3_3 h] at I6
  have I7 := leftCR h 1 3 2 0
  simp only [a_0_2_0 h, a_1_0_0 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_0 h,
      a_3_0_0 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I7
  have I8 := leftCR h 1 3 2 3
  simp only [a_0_2_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I8
  linear_combination ((-1 / 4 : ℝ) * T 3 2 3 + (-1 / 4 : ℝ) * T 3 3 2) * I0 + ((-1 / 4 : ℝ) +
      (1 / 4 : ℝ) * T 3 2 1) * I1 + ((1 / 4 : ℝ) * T 3 3 1) * I2 + ((-1 / 4 : ℝ) * T 3 1 1 +
      (-1 / 4 : ℝ) * T 3 1 3 + (-1 / 4 : ℝ) * T 3 2 2) * I3 + ((1 / 4 : ℝ) +
      (-1 / 4 : ℝ) * T 3 1 2) * I4 + ((-1 / 2 : ℝ)) * I5 + ((-1 / 4 : ℝ) * T 3 1 3) * I6 +
      ((1 / 4 : ℝ) * T 3 1 1 + (1 / 4 : ℝ) * T 3 2 2) * I7 + ((1 / 2 : ℝ)) * I8

theorem a_3_1_2 (h : Table4R T) : T 3 1 2 = 1 := by
  have I0 := leftCR h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_2_0 h, a_3_3_0 h,
      a_3_3_3 h] at I0
  have I1 := leftCR h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I1
  have I2 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I2
  have I3 := leftCR h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_1 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I3
  have I4 := leftCR h 0 3 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_2 h, a_2_2_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I4
  have I5 := leftCR h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I5
  have I6 := leftCR h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I6
  have I7 := leftCR h 0 3 3 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_3 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_3 h, a_2_3_3 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_3_0 h, a_3_3_3 h] at I7
  have I8 := leftCR h 1 3 1 3
  simp only [a_0_1_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_3 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_3 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h,
      a_3_3_0 h, a_3_3_3 h] at I8
  linear_combination ((1 / 2 : ℝ) * T 3 1 3 + (1 / 4 : ℝ) * T 3 3 1) * I0 +
      ((-1 / 4 : ℝ) * T 3 2 1) * I1 + ((1 / 2 : ℝ)) * I2 + ((-1 / 4 : ℝ) * T 3 2 2) * I3 +
      ((1 / 4 : ℝ) * T 3 2 1) * I4 + ((1 / 4 : ℝ) * T 3 3 1) * I5 +
      ((-1 / 4 : ℝ) * T 3 2 3) * I6 + ((-1 / 4 : ℝ)) * I7 + ((-1 / 2 : ℝ)) * I8

theorem a_3_1_3 (h : Table4R T) : T 3 1 3 = 0 := by
  have I0 := leftCR h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_3_0 h,
      a_3_3_3 h] at I0
  have I1 := leftCR h 1 3 1 2
  simp only [a_0_1_2 h, a_1_0_2 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_2 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_2 h, a_3_0_2 h, a_3_1_0 h, a_3_1_1 h,
      a_3_1_2 h, a_3_3_0 h, a_3_3_3 h] at I1
  linear_combination ((-1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1

theorem a_3_3_1 (h : Table4R T) : T 3 3 1 = 0 := by
  have I0 := leftCR h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_3_2_1 (h : Table4R T) : T 3 2 1 = -1 := by
  have I0 := leftCR h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_3_2_2 (h : Table4R T) : T 3 2 2 = 0 := by
  have I0 := leftCR h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem a_3_2_3 (h : Table4R T) : T 3 2 3 = 0 := by
  have I0 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  have I1 := leftCR h 0 3 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_0 h, a_2_2_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_2_1 h, a_3_2_2 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I1
  linear_combination ((-1 / 2 : ℝ)) * I0 + ((1 / 2 : ℝ)) * I1

theorem a_3_3_2 (h : Table4R T) : T 3 3 2 = 0 := by
  have I0 := leftCR h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_2_3 h, a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℝ)) * I0

theorem table4R_forced (h : Table4R T) (i j k : Fin 4) : T i j k = (cdT4 i j k : ℝ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  exacts [(a_0_0_0 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 0 0 0 by decide)),
    (a_0_0_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 0 1 by decide)),
    (a_0_0_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 0 2 by decide)),
    (a_0_0_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 0 3 by decide)),
    (a_0_1_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 1 0 by decide)),
    (a_0_1_1 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 0 1 1 by decide)),
    (a_0_1_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 1 2 by decide)),
    (a_0_1_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 1 3 by decide)),
    (a_0_2_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 2 0 by decide)),
    (a_0_2_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 2 1 by decide)),
    (a_0_2_2 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 0 2 2 by decide)),
    (a_0_2_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 2 3 by decide)),
    (a_0_3_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 3 0 by decide)),
    (a_0_3_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 3 1 by decide)),
    (a_0_3_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 0 3 2 by decide)),
    (a_0_3_3 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 0 3 3 by decide)),
    (a_1_0_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 0 0 by decide)),
    (a_1_0_1 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 1 0 1 by decide)),
    (a_1_0_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 0 2 by decide)),
    (a_1_0_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 0 3 by decide)),
    (a_1_1_0 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 1 1 0 by decide)),
    (a_1_1_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 1 1 by decide)),
    (a_1_1_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 1 2 by decide)),
    (a_1_1_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 1 3 by decide)),
    (a_1_2_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 2 0 by decide)),
    (a_1_2_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 2 1 by decide)),
    (a_1_2_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 2 2 by decide)),
    (a_1_2_3 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 1 2 3 by decide)),
    (a_1_3_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 3 0 by decide)),
    (a_1_3_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 3 1 by decide)),
    (a_1_3_2 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 1 3 2 by decide)),
    (a_1_3_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 1 3 3 by decide)),
    (a_2_0_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 0 0 by decide)),
    (a_2_0_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 0 1 by decide)),
    (a_2_0_2 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 2 0 2 by decide)),
    (a_2_0_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 0 3 by decide)),
    (a_2_1_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 1 0 by decide)),
    (a_2_1_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 1 1 by decide)),
    (a_2_1_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 1 2 by decide)),
    (a_2_1_3 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 2 1 3 by decide)),
    (a_2_2_0 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 2 2 0 by decide)),
    (a_2_2_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 2 1 by decide)),
    (a_2_2_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 2 2 by decide)),
    (a_2_2_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 2 3 by decide)),
    (a_2_3_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 3 0 by decide)),
    (a_2_3_1 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 2 3 1 by decide)),
    (a_2_3_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 3 2 by decide)),
    (a_2_3_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 2 3 3 by decide)),
    (a_3_0_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 0 0 by decide)),
    (a_3_0_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 0 1 by decide)),
    (a_3_0_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 0 2 by decide)),
    (a_3_0_3 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 3 0 3 by decide)),
    (a_3_1_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 1 0 by decide)),
    (a_3_1_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 1 1 by decide)),
    (a_3_1_2 h).trans (by exact_mod_cast (show (1 : ℤ) = cdT4 3 1 2 by decide)),
    (a_3_1_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 1 3 by decide)),
    (a_3_2_0 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 2 0 by decide)),
    (a_3_2_1 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 3 2 1 by decide)),
    (a_3_2_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 2 2 by decide)),
    (a_3_2_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 2 3 by decide)),
    (a_3_3_0 h).trans (by exact_mod_cast (show (-1 : ℤ) = cdT4 3 3 0 by decide)),
    (a_3_3_1 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 3 1 by decide)),
    (a_3_3_2 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 3 2 by decide)),
    (a_3_3_3 h).trans (by exact_mod_cast (show (0 : ℤ) = cdT4 3 3 3 by decide))]

end HRTable

theorem coR_castQ (z : HH) : coR (castQ z) = fun k => (coH z k : ℝ) := by
  funext k; fin_cases k <;> rfl

theorem eR_castQ (i : Fin 4) : eR i = castQ (ofCoH (E i)) := by
  fin_cases i <;> (apply CD.ext <;> apply CD.ext) <;> simp [eR, ofCoR, ER, castQ, ofCoH, E]

/-- **F — the table of the doubling product over the reals is the integer table.** -/
theorem cd_tableR (i j : Fin 4) : coR (eR i * eR j) = fun k => (cdT4 i j k : ℝ) := by
  rw [eR_castQ, eR_castQ, ← castQ_mul, coR_castQ]; rfl

theorem eR_zero : eR 0 = ⟨oneCR, 0⟩ := by
  apply CD.ext <;> apply CD.ext <;> simp [eR, ofCoR, ER, oneCR]

theorem eR_two : eR 2 = ⟨0, oneCR⟩ := by
  apply CD.ext <;> apply CD.ext <;> simp [eR, ofCoR, ER, oneCR]

theorem eR_lo (i : Fin 4) (hi : i.val < 2) : eR i = ⟨(eR i).re, 0⟩ := by
  fin_cases i
  · apply CD.ext <;> apply CD.ext <;> simp [eR, ofCoR, ER]
  · apply CD.ext <;> apply CD.ext <;> simp [eR, ofCoR, ER]
  all_goals exact absurd hi (by decide)

theorem table4R_of {mul : QR → QR → QR} (hd : Demands oneCR mul) (hb : RealBilinear mul)
    (hl : LeftFloor mul) : HRTable.Table4R (tableR mul) := by
  have key : ∀ u v, tmR (tableR mul) u v = coR (mul (ofCoR u) (ofCoR v)) := by
    intro u v
    rw [expandR hd.add_left hd.add_right hb, coR_ofCoR, coR_ofCoR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [key, ofCoR_coR]
    rw [hl]
  · intro j
    show coR (mul (eR 0) (eR j)) = ER j
    rw [eR_zero, hd.unit_left]; exact coR_ofCoR _
  · intro i
    show coR (mul (eR i) (eR 0)) = ER i
    rw [eR_zero, hd.unit_right]; exact coR_ofCoR _
  · intro i j hi hj
    show coR (mul (eR i) (eR j)) = _
    rw [← cd_tableR, eR_lo i hi, eR_lo j hj, hd.old_half, cd_old_half]
  · intro i hi
    show coR (mul (eR i) (eR 2)) = _
    rw [← cd_tableR, eR_lo i hi, eR_two, hd.copy, cd_copy oneCR oneCR_mul]
  · intro j hj
    show coR (mul (eR 2) (eR j)) = _
    rw [← cd_tableR, eR_lo j hj, eR_two, hd.reverses, cd_reverses oneCR oneCR_mul]
  · show coR (mul (eR 2) (eR 2)) = _
    rw [← cd_tableR, eR_two, hd.half_turn, cd_half_turn oneCR oneCR_mul conj_oneCR]

/-- **F — the doubling product on `QR` is real bilinear.** -/
theorem cd_realBilinear : RealBilinear (fun x y : QR => x * y) where
  smul_left r x y := by
    apply CD.ext <;> apply CD.ext <;>
      simp only [sc, re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub,
        cd_conj_re, cd_conj_im, conjR] <;> ring
  smul_right r x y := by
    apply CD.ext <;> apply CD.ext <;>
      simp only [sc, re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub,
        cd_conj_re, cd_conj_im, conjR] <;> ring

/-- **F — THE PRODUCT IS FORCED AT THE REAL QUATERNION RUNG.** A product on `QR = CD (CD ℝ)`,
additive and real bilinear, meeting the demands of `TheDoublingProductIsForced` (`⟨1,
    0⟩` a two-sided
unit, the old half multiplying as `CD ℝ`, the new half the copy, the new unit squaring to the
half-turn, crossing the new unit reversing what crosses) and the left pairwise floor,
    is the doubling
product. -/
theorem the_product_is_forced_HR (mul : QR → QR → QR) (hd : Demands oneCR mul)
    (hb : RealBilinear mul) (hl : LeftFloor mul) : ∀ x y, mul x y = x * y := by
  intro x y
  have hT := HRTable.table4R_forced (table4R_of hd hb hl)
  have hc := cd_demands oneCR oneCR_mul mul_oneCR conj_oneCR
  have e1 := expandR hd.add_left hd.add_right hb x y
  have e2 := expandR hc.add_left hc.add_right cd_realBilinear x y
  have htab : tableR mul = tableR (fun a b : QR => a * b) := by
    funext i j k
    rw [hT i j k]
    show _ = coR (eR i * eR j) k
    rw [cd_tableR]
  have : coR (mul x y) = coR (x * y) := by rw [e1, htab, ← e2]
  rw [← ofCoR_coR (mul x y), this, ofCoR_coR]

/-! ## §2 — the unit passages and the directions -/

/-- The real coordinate of a passage composed with its reversal. -/
def N (q : QR) : ℝ := (q * conj q).re.re

/-- **F — a passage composed with its reversal reads the sum of the four squares.** -/
theorem N_eq (q : QR) : N q = q.re.re ^ 2 + q.re.im ^ 2 + q.im.re ^ 2 + q.im.im ^ 2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  simp only [N, re_mul, re_neg, im_neg, cd_re_sub, cd_conj_re,
    cd_conj_im, conjR]
  ring

/-- **F — a passage composed with its reversal is real.** -/
theorem mul_conj_real (q : QR) : q * conj q = ⟨⟨N q, 0⟩, 0⟩ := by
  rw [N_eq]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, conjR, re_zero, im_zero] <;> ring

/-- **F — the reversal composed with a passage is real.** -/
theorem conj_mul_real (q : QR) : conj q * q = ⟨⟨N q, 0⟩, 0⟩ := by
  rw [N_eq]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, conjR, re_zero, im_zero] <;> ring

/-- **F — the reading is multiplicative.** -/
theorem N_mul (q r : QR) : N (q * r) = N q * N r := by
  rw [N_eq, N_eq, N_eq]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := r
  simp only [re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub, cd_conj_re,
    cd_conj_im, conjR]
  ring

theorem N_conj (q : QR) : N (conj q) = N q := by
  rw [N_eq, N_eq]
  simp only [cd_conj_re, cd_conj_im, conjR, re_neg, im_neg]
  ring

/-- **F — the real quaternions associate.** -/
theorem mul_assocR (x y z : QR) : x * y * z = x * (y * z) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
  obtain ⟨⟨l, m⟩, ⟨n, o⟩⟩ := z
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, conjR] <;> ring

/-- **F — the reversal reverses products.** -/
theorem conj_mulR (x y : QR) : conj (x * y) = conj y * conj x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := y
  apply CD.ext <;> apply CD.ext <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, conjR] <;> ring

/-- **The unit passages**: `N q = 1`. -/
def S3 : Set QR := {q | N q = 1}

/-- **The unit directions the reversal negates**: pure (`re = 0`) with `N p = 1`. -/
def S2 : Set QR := {p | p.re.re = 0 ∧ N p = 1}

/-- **F — the reversal negates the pure elements.** -/
theorem conj_pure {p : QR} (hp : p.re.re = 0) : conj p = -p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only at hp
  subst hp
  apply CD.ext <;> apply CD.ext <;> simp [cd_conj_re, cd_conj_im, conjR]

/-! ## §3 — the turn -/

/-- **The turn**: forward through `q` and back through its reversal, `x ↦ (q·x)·conj q`. -/
def turn (q x : QR) : QR := (q * x) * conj q

theorem re_turn (q x : QR) : (turn q x).re.re = N q * x.re.re := by
  rw [N_eq]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := x
  simp only [turn, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
    cd_conj_re, cd_conj_im, conjR]
  ring

theorem N_turn (q x : QR) : N (turn q x) = N q ^ 2 * N x := by
  rw [turn, N_mul, N_mul, N_conj]; ring

/-- **F — the turn of a unit passage keeps the pure part pure.** -/
theorem turn_pure {q x : QR} (hq : q ∈ S3) (hx : x.re.re = 0) : (turn q x).re.re = 0 := by
  rw [re_turn, hx, mul_zero]

/-- **F — the turn of a unit passage keeps the reading.** -/
theorem turn_N {q : QR} (hq : q ∈ S3) (x : QR) : N (turn q x) = N x := by
  rw [N_turn, show N q = 1 from hq]; ring

/-- **F — the turns compose**: `turn (q·r) = turn q ∘ turn r`. -/
theorem turn_mul (q r : QR) : turn (q * r) = turn q ∘ turn r := by
  funext x
  simp only [turn, Function.comp, conj_mulR, mul_assocR]

/-! ## §4 — the turn of the radial mediator -/

/-- **The radial mediator** `iR = ⟨⟨0, 1⟩, 0⟩`, the first doubling's new unit. -/
def iR : QR := ⟨⟨0, 1⟩, 0⟩

/-- The second doubling's new unit `jR = ⟨0, ⟨1, 0⟩⟩`. -/
def jR : QR := ⟨0, ⟨1, 0⟩⟩

/-- **The Hopf map**: the turn of the radial mediator, `hopf q = (q·iR)·conj q`. -/
def hopf (q : QR) : QR := turn q iR

/-- **F — the coordinates of the turn of the radial mediator.** -/
theorem hopf_coords (q : QR) :
    hopf q = ⟨⟨0, q.re.re ^ 2 + q.re.im ^ 2 - q.im.re ^ 2 - q.im.im ^ 2⟩,
      ⟨2 * q.re.re * q.im.im + 2 * q.re.im * q.im.re,
        2 * q.re.im * q.im.im - 2 * q.re.re * q.im.re⟩⟩ := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q
  apply CD.ext <;> apply CD.ext <;>
    simp only [hopf, turn, iR, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub,
      cd_im_sub, cd_conj_re, cd_conj_im, conjR, re_zero, im_zero] <;> ring

theorem N_iR : N iR = 1 := by rw [N_eq]; simp [iR]

/-- **F — a unit passage turns the radial mediator to a unit direction.** -/
theorem hopf_mem {q : QR} (hq : q ∈ S3) : hopf q ∈ S2 :=
  ⟨by rw [hopf, re_turn]; simp [iR], by rw [hopf, turn_N hq, N_iR]⟩

theorem turn_sc (s : ℝ) (w x : QR) : turn (sc s w) x = sc (s ^ 2) (turn w x) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := w
  obtain ⟨⟨e, f⟩, ⟨g, k⟩⟩ := x
  apply CD.ext <;> apply CD.ext <;>
    simp only [sc, turn, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, conjR] <;> ring

theorem N_sc (s : ℝ) (w : QR) : N (sc s w) = s ^ 2 * N w := by
  rw [N_eq, N_eq]; simp only [sc]; ring

theorem hopf_jR : hopf jR = -iR := by
  rw [hopf_coords]
  apply CD.ext <;> apply CD.ext <;> simp [jR, iR]

/-- **F — the turn of the radial mediator reaches every unit direction.** For `p ∈ S2` with
`p ≠ −iR`, `w = 1 − p·iR` has `N w = 2(1 + p₁)` and `turn w iR = N w · p`, so `w / √(N w)` is a unit
passage turning `iR` to `p`; `jR` turns `iR` to `−iR`. -/
theorem hopf_surjective {p : QR} (hp : p ∈ S2) : ∃ q ∈ S3, hopf q = p := by
  obtain ⟨⟨p0, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨h0, hn⟩ := hp
  simp only at h0
  subst h0
  rw [N_eq] at hn
  simp only at hn
  by_cases hb : b = -1
  · subst hb
    have hc : c = 0 := by nlinarith
    have hd : d = 0 := by nlinarith
    subst hc; subst hd
    refine ⟨jR, by show N jR = 1; rw [N_eq]; simp [jR], ?_⟩
    rw [hopf_jR]
    apply CD.ext <;> apply CD.ext <;> simp [iR]
  · have hpos : 0 < 2 * (1 + b) := by
      have : -1 ≤ b := by nlinarith
      have : -1 < b := lt_of_le_of_ne this (Ne.symm hb)
      linarith
    set w : QR := ⟨⟨1 + b, 0⟩, ⟨-d, c⟩⟩ with hw
    have hNw : N w = 2 * (1 + b) := by rw [N_eq, hw]; simp only; nlinarith
    have hturn : turn w iR = sc (2 * (1 + b)) ⟨⟨0, b⟩, ⟨c, d⟩⟩ := by
      apply CD.ext <;> apply CD.ext <;>
        simp only [hw, sc, turn, iR, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub,
          cd_im_sub, cd_conj_re, cd_conj_im, conjR, re_zero, im_zero] <;> nlinarith
    set s := 1 / Real.sqrt (2 * (1 + b)) with hs
    have hs2 : s ^ 2 * (2 * (1 + b)) = 1 := by
      rw [hs, div_pow, one_pow, Real.sq_sqrt hpos.le]; exact one_div_mul_cancel hpos.ne'
    refine ⟨sc s w, ?_, ?_⟩
    · show N (sc s w) = 1
      rw [N_sc, hNw, hs2]
    · rw [hopf, turn_sc, hturn]
      apply CD.ext <;> apply CD.ext <;> simp only [sc] <;> rw [← mul_assoc, hs2, one_mul]

/-- **F — the old half is exactly what commutes with the radial mediator.** -/
theorem commutes_iR_iff (u : QR) : u * iR = iR * u ↔ u.im = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := u
  constructor
  · intro h
    have h1 := congrArg (fun z : QR => z.im.re) h
    have h2 := congrArg (fun z : QR => z.im.im) h
    simp only [iR, re_mul, im_mul, re_add, im_add, cd_conj_re, cd_conj_im, conjR, re_zero,
        im_zero] at h1 h2
    apply CD.ext <;> simp <;> linarith
  · intro h
    simp only at h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := ⟨congrArg CD.re h, congrArg CD.im h⟩
    apply CD.ext <;> apply CD.ext <;>
      simp [iR, re_mul, im_mul, cd_re_sub, cd_im_sub, cd_conj_re, cd_conj_im, conjR]

theorem turn_old (c : CD ℝ) (hc : c.re ^ 2 + c.im ^ 2 = 1) : turn ⟨c, 0⟩ iR = iR := by
  obtain ⟨a, b⟩ := c
  simp only at hc
  apply CD.ext <;> apply CD.ext <;>
    simp only [turn, iR, re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, conjR, re_zero, im_zero] <;> nlinarith

/-- **F — the fiber is the previous level's unit circle.** Two unit passages turn the radial
mediator to the same direction exactly when one is the other times an element `⟨c, 0⟩` of the old
half with `c.re² + c.im² = 1`. -/
theorem hopf_fiber {q q' : QR} (hq : q ∈ S3) (hq' : q' ∈ S3) :
    hopf q = hopf q' ↔ ∃ c : CD ℝ, c.re ^ 2 + c.im ^ 2 = 1 ∧ q' = q * ⟨c, 0⟩ := by
  constructor
  · intro h
    set u := conj q * q' with hu
    have hNu : N u = 1 := by rw [hu, N_mul, N_conj, show N q = 1 from hq,
        show N q' = 1 from hq']; ring
    have hqu : q * u = q' := by
      rw [hu, ← mul_assocR, mul_conj_real, show N q = 1 from hq]
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := q'
      apply CD.ext <;> apply CD.ext <;>
        simp [re_mul, im_mul, conjR]
    have h1 : turn q (turn u iR) = turn q iR := by
      rw [← Function.comp_apply (f := turn q), ← turn_mul, hqu]; exact h.symm
    have hback : ∀ x, turn (conj q) (turn q x) = x := by
      intro x
      rw [← Function.comp_apply (f := turn (conj q)), ← turn_mul, conj_mul_real,
        show N q = 1 from hq]
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      apply CD.ext <;> apply CD.ext <;>
        simp [turn, re_mul, im_mul, cd_re_sub, cd_im_sub, cd_conj_re, cd_conj_im, conjR]
    have h2 : turn u iR = iR := by rw [← hback (turn u iR), h1, hback]
    have hc2 := congrArg (fun z : QR => z.im.re) h2
    have hc3 := congrArg (fun z : QR => z.im.im) h2
    have hc1 := congrArg (fun z : QR => z.re.im) h2
    have hN := hNu
    rw [N_eq] at hN
    rw [show turn u iR = hopf u from rfl, hopf_coords] at hc1 hc2 hc3
    simp only [iR, re_zero, im_zero] at hc1 hc2 hc3
    have hcd : u.im.re ^ 2 + u.im.im ^ 2 = 0 := by nlinarith
    have hc : u.im.re = 0 := by nlinarith
    have hd : u.im.im = 0 := by nlinarith
    refine ⟨u.re, by nlinarith, ?_⟩
    rw [← hqu]
    congr 1
    apply CD.ext
    · rfl
    · apply CD.ext <;> simp [hc, hd]
  · rintro ⟨c, hc, rfl⟩
    show turn q iR = turn (q * ⟨c, 0⟩) iR
    rw [turn_mul, Function.comp_apply, turn_old c hc]

/-! ## §5 — continuity -/

/-- The coordinate form of the turn of the radial mediator, `ℝ⁴ → ℝ³`. -/
def hopfCoord (v : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2, 2 * v 0 * v 3 + 2 * v 1 * v 2, 2 * v 1 * v 3 -
      2 * v 0 * v 2]

/-- **F — `hopfCoord` reads the pure coordinates of the turn of the radial mediator.** -/
theorem hopfCoord_eq (q : QR) :
    hopfCoord (coR q) = ![(hopf q).re.im, (hopf q).im.re, (hopf q).im.im] := by
  rw [hopf_coords]; rfl

/-- **F — the coordinate form is continuous.** -/
theorem continuous_hopfCoord : Continuous hopfCoord := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp only [hopfCoord] <;> fun_prop

/-! ## §6 — the whole-level map is the restriction -/

section Discrete
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (levelElements axis vD normOf)

theorem castQ_conj (z : HH) : castQ (conj z) = conj (castQ z) := by
  apply CD.ext <;> apply CD.ext <;>
    simp [castQ, cd_conj_re, cd_conj_im, conjR,
      RET.Convergence.ThePositionsAreTheAnticommutingUnits.conjZ]

theorem axis_vD : axis vD = (⟨⟨0, 1⟩, 0⟩ : HH) := by decide

theorem castQ_axis : castQ (axis vD) = iR := by
  rw [axis_vD]; apply CD.ext <;> apply CD.ext <;> simp [castQ, iR]

theorem level_turn_divides : ∀ s ∈ levelElements,
    RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.turn s (axis vD) =
      ⟨⟨normOf s * (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s).re.re,
        normOf s * (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s).re.im⟩,
       ⟨normOf s * (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s).im.re,
        normOf s * (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s).im.im⟩⟩ := by
  decide

theorem level_norm_pos : ∀ s ∈ levelElements, 0 < normOf s := by decide

theorem N_castQ (z : HH) : N (castQ z) = (normOf z : ℝ) := by
  rw [N_eq]; simp [castQ, normOf]

/-- **F — the whole-level map is the restriction of the turn of the radial mediator.** For each of
the 48 whole-level elements `s`, the shipped `TheWholeLevelsFiberOverTheDirections.hopf s`,
    read over
`ℝ`, is `hopf` of the unit passage `s / √(normOf s)`. -/
theorem the_whole_level_map_is_the_restriction : ∀ s ∈ levelElements,
    castQ (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s) =
      hopf (sc (1 / Real.sqrt (normOf s)) (castQ s)) ∧
    sc (1 / Real.sqrt (normOf s)) (castQ s) ∈ S3 := by
  intro s hs
  have hpos : (0 : ℝ) < normOf s := by exact_mod_cast level_norm_pos s hs
  have ht : (1 / Real.sqrt (normOf s)) ^ 2 * (normOf s : ℝ) = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]; exact one_div_mul_cancel hpos.ne'
  refine ⟨?_, ?_⟩
  · rw [hopf, turn_sc, ← castQ_axis, turn, ← castQ_conj, ← castQ_mul, ← castQ_mul]
    have hd := level_turn_divides s hs
    unfold RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.turn at hd
    rw [hd]
    apply CD.ext <;> apply CD.ext <;> simp only [sc, castQ] <;> push_cast <;>
      rw [← mul_assoc, ht, one_mul]
  · show N _ = 1
    rw [N_sc, N_castQ, ht]

/-- **F — the unit passages from the whole level turn the radial mediator onto the six signed
axes**, and the fiber over the first axis is the previous level (shipped
`hopf_lands_on_a_signed_axis`, `fiber_iff_previous_level`). -/
theorem the_whole_level_lands_on_the_axes : ∀ s ∈ levelElements,
    hopf (sc (1 / Real.sqrt (normOf s)) (castQ s)) ∈
      (RET.Convergence.TheWholeLevelsFiberOverTheDirections.signedAxes.map castQ) ∧
    (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s = axis vD ↔ s.im = 0) := by
  intro s hs
  refine ⟨?_, RET.Convergence.TheWholeLevelsFiberOverTheDirections.fiber_iff_previous_level s hs⟩
  rw [← (the_whole_level_map_is_the_restriction s hs).1]
  exact List.mem_map_of_mem
    (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf_lands_on_a_signed_axis s hs)

end Discrete

/-! ## §7 — capstone -/

/-- **F (capstone) — the turn of the forced quaternions is the Hopf map.**

(i) A real-bilinear product on `QR` meeting the demands and the left floor is the doubling product.
(ii) A passage composed with its reversal is real, and its reading is multiplicative.
(iii) The turn of a unit passage keeps the pure part pure and keeps the reading; turns compose.
(iv) The turn of the radial mediator sends the unit passages onto the unit directions, and two unit
passages have the same image exactly when they differ by an element of the previous level's unit
circle.
(v) Its coordinate form `ℝ⁴ → ℝ³` is continuous.
(vi) On the 48 whole-level elements, normalized, it is the shipped whole-level map. -/
theorem the_turn_is_the_hopf_map :
    (∀ mul : QR → QR → QR, Demands oneCR mul → RealBilinear mul → LeftFloor mul →
      ∀ x y, mul x y = x * y) ∧
    (∀ q : QR, q * conj q = ⟨⟨N q, 0⟩, 0⟩) ∧ (∀ q r : QR, N (q * r) = N q * N r) ∧
    (∀ q ∈ S3, ∀ x : QR, x.re.re = 0 → (turn q x).re.re = 0 ∧ N (turn q x) = N x) ∧
    (∀ q r : QR, turn (q * r) = turn q ∘ turn r) ∧
    (∀ q ∈ S3, hopf q ∈ S2) ∧ (∀ p ∈ S2, ∃ q ∈ S3, hopf q = p) ∧
    (∀ q ∈ S3, ∀ q' ∈ S3,
      hopf q = hopf q' ↔ ∃ c : CD ℝ, c.re ^ 2 + c.im ^ 2 = 1 ∧ q' = q * ⟨c, 0⟩) ∧
    Continuous hopfCoord ∧
    (∀ s ∈ RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.levelElements,
      castQ (RET.Convergence.TheWholeLevelsFiberOverTheDirections.hopf s) =
        hopf (sc (1 / Real.sqrt
          (RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels.normOf s)) (castQ s))) :=
  ⟨the_product_is_forced_HR, mul_conj_real, N_mul,
    fun q hq x hx => ⟨turn_pure hq hx, turn_N hq x⟩, turn_mul,
    fun q hq => hopf_mem hq, fun p hp => hopf_surjective hp,
    fun q hq q' hq' => hopf_fiber hq hq', continuous_hopfCoord,
    fun s hs => (the_whole_level_map_is_the_restriction s hs).1⟩

#print axioms the_product_is_forced_HR
#print axioms mul_conj_real
#print axioms N_mul
#print axioms turn_mul
#print axioms hopf_mem
#print axioms hopf_surjective
#print axioms commutes_iR_iff
#print axioms hopf_fiber
#print axioms continuous_hopfCoord
#print axioms the_whole_level_map_is_the_restriction
#print axioms the_whole_level_lands_on_the_axes
#print axioms the_turn_is_the_hopf_map

end RET.Convergence.TheTurnOfTheForcedQuaternionsIsTheHopfMap
