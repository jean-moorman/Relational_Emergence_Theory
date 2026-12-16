/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingProductIsForced — on `HH = CD CC` and on `OO = CD HH`, a product meeting the demands
  of the doubling and the pairwise floor is the doubling product

## §1 — the demands

For a carrier `CD A` with a unit `one : A`, `Demands one mul` says: `mul` is additive in each
argument; `⟨one, 0⟩` is a two-sided unit; **the old half** multiplies as `A`,
`⟨a, 0⟩⟨c, 0⟩ = ⟨ac, 0⟩`; **the new half is the copy**, `⟨a, 0⟩⟨0, one⟩ = ⟨0, a⟩`; **the new unit
squares to the half-turn**, `⟨0, one⟩⟨0, one⟩ = ⟨−one, 0⟩`; **crossing the new unit reverses what
crosses**, `⟨0, one⟩⟨a, 0⟩ = ⟨0, conj a⟩`. **The pairwise floor** — any two elements associate — is
`LeftFloor mul : (x·x)·y = x·(x·y)` and `RightFloor mul : (y·x)·x = y·(x·x)`.

The doubling product meets the demands for any unit fixed by `conj` (`cd_demands`); on `HH` it
meets the left floor (`cd_meets_HH`), on `OO` both floors (`cd_meets_OO`).

## §2 — the table of a bilinear product

`E a` is the `a`-th unit coordinate vector and `tm T u v = ∑ᵢ ∑ⱼ uᵢvⱼ • T i j` the product read
off a table `T`. A product additive in each argument is its table:
`co (mul x y) = tm T (co x) (co y)`, with `T i j` the coordinates of the product of the `i`-th and
`j`-th unit elements (`expand`).

## §3 — the quaternion rung

The demands fix 11 of the 16 basis products on `HH`. The left floor, read at `x = eₚ + e_q`,
`y = eᵣ` and coordinate `k` (`HHTable.leftC`), fixes the remaining 20 coordinates, each by a
`linear_combination` of such instances with polynomial coefficients (`HHTable.table4_forced`).
Hence **`the_product_is_forced_HH`**: a product on `HH` meeting the demands and the left floor is
the doubling product.

## §4 — the octonion rung

The demands fix 31 of the 64 basis products on `OO`. Each of the remaining 33 is fixed by one
instance of a floor at `x = eₚ + e_q`, `y = eᵣ`. For `eᵢeⱼ = e₅e₅, e₆e₆, e₇e₇, e₇e₁` the instance
fixes `(eᵢeⱼ)·eₐ` with `a = 1, 2, 3, 2`, where `eₐeₐ = −e₀`, and right multiplication by such a
unit undoes itself up to sign (`OOTable.inv_right`). Hence `OOTable.table8_forced` and
**`the_product_is_forced_OO`**: a product on `OO` meeting the demands and both floors is the
doubling product.

## §5 — the new unit and its reversal

With `ℓ = ⟨0, 1⟩`: `ℓ·conj ℓ = 1` and `conj ℓ = −ℓ`, hence `ℓ·ℓ = −1`, on `HH` and on `OO`
(`ellH_mul_conj`, `conj_ellH`, `ellH_sq`, `ellO_mul_conj`, `conj_ellO`, `ellO_sq`).
**A passage composed with its reversal is real**: `x·conj x` is the sum of the squares of the
coordinates of `x`, placed on the unit (`mul_conj_HH`, `mul_conj_OO`).

## §6 — each demand is load-bearing

* the **central product** `⟨a, b⟩⟨c, d⟩ = ⟨ac − bd, ad + bc⟩` on `OO` is additive, unital,
  multiplies the old half as `HH`, makes the new half the copy, squares the new unit to the
  half-turn and meets both floors, but crossing the new unit does not reverse what crosses, and it
  is not the doubling product (`the_central_product_drops_only_the_reversal`);
* the **perturbed products** `pertH` (`e₃e₃ = −2`) and `pertO` (a bilinear correction supported
  on `e₁, e₅, e₆`) meet every demand, are not the doubling product, and fail the left floor
  (`the_floor_is_load_bearing_HH`, `the_floor_is_load_bearing_OO`).

## §7 — the next doubling

On the sedenions `SS = CD OO` the doubling product is not left alternative
(`the_next_doubling_loses_the_floor`, from
`TheBreakIsWhatTheNextDoublingLoses.the_break_makes_the_sedenions_non_alternative`) and has a
zero divisor (`the_next_doubling_has_a_zero_divisor`, from
`CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra`).

## §8 — capstone

`the_doubling_product_is_forced` assembles §1–§7, with §3 and §4 stated as `↔`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.CayleyDicksonZeroDivisorCap
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheDoublingProductIsForced

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.TheGluingFloorHoldsForEveryPair
  (cd_re_sub cd_im_sub cd_conj_re cd_conj_im int_conj)

/-! ## §1 — the demands -/

/-- The unit of the complex rung, `⟨1, 0⟩ : CC`. -/
def oneCC : CC := ⟨1, 0⟩

/-- The unit of the quaternion rung, `⟨oneCC, 0⟩ : HH`. -/
def oneHH : HH := ⟨oneCC, 0⟩

/-- **The demands on a product on the doubled carrier `CD A`**, for a chosen unit `one : A`:
`mul` is additive in each argument; `⟨one, 0⟩` is a two-sided unit; **the old half** multiplies as
`A` (`⟨a, 0⟩⟨c, 0⟩ = ⟨ac, 0⟩`); **the new half is the copy** (`⟨a, 0⟩⟨0, one⟩ = ⟨0, a⟩`); **the new
unit squares to the half-turn** (`⟨0, one⟩⟨0, one⟩ = ⟨−one, 0⟩`); **crossing the new unit reverses
what crosses** (`⟨0, one⟩⟨a, 0⟩ = ⟨0, conj a⟩`). -/
structure Demands {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (one : A)
    (mul : CD A → CD A → CD A) : Prop where
  add_left : ∀ x y z, mul (x + y) z = mul x z + mul y z
  add_right : ∀ x y z, mul x (y + z) = mul x y + mul x z
  unit_left : ∀ x, mul ⟨one, 0⟩ x = x
  unit_right : ∀ x, mul x ⟨one, 0⟩ = x
  old_half : ∀ a c : A, mul ⟨a, 0⟩ ⟨c, 0⟩ = ⟨a * c, 0⟩
  copy : ∀ a : A, mul ⟨a, 0⟩ ⟨0, one⟩ = ⟨0, a⟩
  half_turn : mul ⟨0, one⟩ ⟨0, one⟩ = ⟨-one, 0⟩
  reverses : ∀ a : A, mul ⟨0, one⟩ ⟨a, 0⟩ = ⟨0, conj a⟩

/-- **The pairwise floor, left**: `(x·x)·y = x·(x·y)`. -/
def LeftFloor {B : Type*} (mul : B → B → B) : Prop := ∀ x y, mul (mul x x) y = mul x (mul x y)

/-- **The pairwise floor, right**: `(y·x)·x = y·(x·x)`. -/
def RightFloor {B : Type*} (mul : B → B → B) : Prop := ∀ x y, mul (mul y x) x = mul y (mul x x)

section CDLaws
variable {A : Type*} [NonUnitalNonAssocRing A] [StarConj A]

theorem cd_unit_left (one : A) (h1 : ∀ a : A, one * a = a) (h2 : ∀ a : A, a * one = a)
    (x : CD A) : (⟨one, 0⟩ : CD A) * x = x := by
  ext <;> simp [h1, h2]

theorem cd_unit_right (one : A) (h2 : ∀ a : A, a * one = a) (h3 : conj one = one)
    (x : CD A) : x * (⟨one, 0⟩ : CD A) = x := by
  ext <;> simp [h2, h3, StarConj.conj_zero]

theorem cd_old_half (a c : A) : (⟨a, 0⟩ : CD A) * ⟨c, 0⟩ = ⟨a * c, 0⟩ := by
  ext <;> simp [StarConj.conj_zero]

theorem cd_copy (one : A) (h1 : ∀ a : A, one * a = a) (a : A) :
    (⟨a, 0⟩ : CD A) * ⟨0, one⟩ = ⟨0, a⟩ := by
  ext <;> simp [h1, StarConj.conj_zero]

theorem cd_half_turn (one : A) (h1 : ∀ a : A, one * a = a) (h3 : conj one = one) :
    (⟨0, one⟩ : CD A) * ⟨0, one⟩ = ⟨-one, 0⟩ := by
  ext <;> simp [h1, h3, StarConj.conj_zero]

theorem cd_reverses (one : A) (h1 : ∀ a : A, one * a = a) (a : A) :
    (⟨0, one⟩ : CD A) * ⟨a, 0⟩ = ⟨0, conj a⟩ := by
  ext <;> simp [h1, StarConj.conj_zero]

/-- **F — the doubling product meets the demands**, for any unit of `A` fixed by `conj`. -/
theorem cd_demands (one : A) (h1 : ∀ a : A, one * a = a) (h2 : ∀ a : A, a * one = a)
    (h3 : conj one = one) : Demands one (fun x y : CD A => x * y) where
  add_left x y z := add_mul x y z
  add_right x y z := mul_add x y z
  unit_left := cd_unit_left one h1 h2
  unit_right := cd_unit_right one h2 h3
  old_half := cd_old_half
  copy := cd_copy one h1
  half_turn := cd_half_turn one h1 h3
  reverses := cd_reverses one h1

end CDLaws

theorem oneCC_mul (a : CC) : oneCC * a = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneCC]

theorem mul_oneCC (a : CC) : a * oneCC = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneCC, int_conj]

theorem conj_oneCC : conj oneCC = oneCC := by decide

theorem oneHH_mul (a : HH) : oneHH * a = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneHH, oneCC_mul, mul_oneCC]

theorem mul_oneHH (a : HH) : a * oneHH = a := by
  obtain ⟨a0, a1⟩ := a
  ext <;> simp [oneHH, mul_oneCC, conj_oneCC, StarConj.conj_zero]

theorem conj_oneHH : conj oneHH = oneHH := by decide

/-- **F — the doubling product on `HH` meets the demands and the left floor.** -/
theorem cd_meets_HH : Demands oneCC (fun x y : HH => x * y) ∧ LeftFloor (fun x y : HH => x * y) :=
  ⟨cd_demands oneCC oneCC_mul mul_oneCC conj_oneCC,
    fun x y => RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.quaternions_associate x x y⟩

/-- **F — the doubling product on `OO` meets the demands and both floors.** -/
theorem cd_meets_OO : Demands oneHH (fun x y : OO => x * y) ∧ LeftFloor (fun x y : OO => x * y) ∧
    RightFloor (fun x y : OO => x * y) :=
  ⟨cd_demands oneHH oneHH_mul mul_oneHH conj_oneHH,
    RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative,
    RET.Convergence.TheGluingFloorHoldsForEveryPair.right_alternative⟩

/-! ## §2 — the table of a bilinear product -/

section Table
variable {n : ℕ}

/-- The `a`-th unit coordinate vector. -/
def E (a : Fin n) : Fin n → ℤ := Pi.single a 1

/-- The product read off a table `T`: `tm T u v = ∑ᵢ ∑ⱼ uᵢ vⱼ • T i j`. -/
def tm (T : Fin n → Fin n → Fin n → ℤ) (u v : Fin n → ℤ) : Fin n → ℤ :=
  ∑ i, ∑ j, (u i * v j) • T i j

variable (T : Fin n → Fin n → Fin n → ℤ)

theorem tm_add_left (u u' v : Fin n → ℤ) : tm T (u + u') v = tm T u v + tm T u' v := by
  simp only [tm, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

theorem tm_add_right (u v v' : Fin n → ℤ) : tm T u (v + v') = tm T u v + tm T u v' := by
  simp only [tm, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

theorem tm_neg_left (u v : Fin n → ℤ) : tm T (-u) v = -tm T u v := by
  simp only [tm, Pi.neg_apply, neg_mul, neg_smul, Finset.sum_neg_distrib]

theorem tm_neg_right (u v : Fin n → ℤ) : tm T u (-v) = -tm T u v := by
  simp only [tm, Pi.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib]

theorem tm_E_left (a : Fin n) (v : Fin n → ℤ) : tm T (E a) v = ∑ j, v j • T a j := by
  unfold tm
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [E, hb]) (by simp)]
  simp [E]

theorem tm_E_right (u : Fin n → ℤ) (b : Fin n) : tm T u (E b) = ∑ i, u i • T i b := by
  simp only [tm, E, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem tm_E_E (a b : Fin n) : tm T (E a) (E b) = T a b := by
  rw [tm_E_left]
  simp only [E, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

theorem sum_smul_E (w : Fin n → ℤ) : ∑ i, w i • E i = w := by
  funext k
  simp [E, Finset.sum_apply, Pi.single_apply]

theorem tm_unit_left (z : Fin n) (h0 : ∀ j, T z j = E j) (w : Fin n → ℤ) : tm T (E z) w = w := by
  rw [tm_E_left]; simp only [h0]; exact sum_smul_E w

theorem tm_unit_right (z : Fin n) (h0 : ∀ i, T i z = E i) (w : Fin n → ℤ) :
    tm T w (E z) = w := by
  rw [tm_E_right]; simp only [h0]; exact sum_smul_E w

end Table

section Expand
variable {n : ℕ} {M : Type*} [AddCommGroup M]

theorem decomp (co : M →+ (Fin n → ℤ)) (ofCo : (Fin n → ℤ) →+ M) (hof : ∀ x, ofCo (co x) = x)
    {X : Type*} [AddCommGroup X] (g : M →+ X) (x : M) :
    g x = ∑ i, co x i • g (ofCo (E i)) := by
  conv_lhs => rw [← hof x, ← sum_smul_E (co x)]
  rw [map_sum, map_sum]
  simp only [map_zsmul]

/-- **F — a bilinear product is its table.** For coordinates `co` with inverse `ofCo`, any product
additive in each argument satisfies `co (mul x y) = tm T (co x) (co y)`, where `T i j` is the
product of the `i`-th and `j`-th unit elements. -/
theorem expand (co : M →+ (Fin n → ℤ)) (ofCo : (Fin n → ℤ) →+ M) (hof : ∀ x, ofCo (co x) = x)
    (mul : M → M → M) (hl : ∀ x y z, mul (x + y) z = mul x z + mul y z)
    (hr : ∀ x y z, mul x (y + z) = mul x y + mul x z) (x y : M) :
    co (mul x y) = tm (fun i j => co (mul (ofCo (E i)) (ofCo (E j)))) (co x) (co y) := by
  have h1 := decomp co ofCo hof
    (co.comp (AddMonoidHom.mk' (fun x => mul x y) (fun a b => hl a b y))) x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply] at h1
  rw [h1, tm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h2 := decomp co ofCo hof (co.comp (AddMonoidHom.mk' (fun y => mul (ofCo (E i)) y)
    (fun a b => hr _ a b))) y
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply] at h2
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_smul]

end Expand

/-! ## §3 — the quaternion rung: the left floor forces the product -/

/-- Coordinates on `HH`. -/
def coH : HH →+ (Fin 4 → ℤ) where
  toFun x := ![x.re.re, x.re.im, x.im.re, x.im.im]
  map_zero' := by funext k; fin_cases k <;> rfl
  map_add' x y := by funext k; fin_cases k <;> rfl

/-- The element of `HH` with given coordinates. -/
def ofCoH : (Fin 4 → ℤ) →+ HH where
  toFun v := ⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofCoH_coH (x : HH) : ofCoH (coH x) = x := rfl

theorem coH_ofCoH (v : Fin 4 → ℤ) : coH (ofCoH v) = v := by
  funext k; fin_cases k <;> rfl

/-- The table of the doubling product on `HH`. -/
def cdT4 (i j : Fin 4) : Fin 4 → ℤ := coH (ofCoH (E i) * ofCoH (E j))

namespace HHTable

/-- What the demands and the left floor say about a table on `Fin 4`. -/
structure Table4 (T : Fin 4 → Fin 4 → Fin 4 → ℤ) : Prop where
  left : ∀ u v, tm T (tm T u u) v = tm T u (tm T u v)
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 4, i.val < 2 → j.val < 2 → T i j = cdT4 i j
  copy : ∀ i : Fin 4, i.val < 2 → T i 2 = cdT4 i 2
  rev : ∀ j : Fin 4, j.val < 2 → T 2 j = cdT4 2 j
  half : T 2 2 = cdT4 2 2

variable {T : Fin 4 → Fin 4 → Fin 4 → ℤ}

/-- The left floor at `x = eₚ + e_q`, `y = eᵣ`, read at coordinate `k`. -/
theorem leftC (h : Table4 T) (p q r k : Fin 4) :
    (T p p 0 + T p q 0 + T q p 0 + T q q 0) * T 0 r k +
      (T p p 1 + T p q 1 + T q p 1 + T q q 1) * T 1 r k +
      (T p p 2 + T p q 2 + T q p 2 + T q q 2) * T 2 r k +
      (T p p 3 + T p q 3 + T q p 3 + T q q 3) * T 3 r k =
    (T p 0 k + T q 0 k) * (T p r 0 + T q r 0) + (T p 1 k + T q 1 k) * (T p r 1 + T q r 1) +
      (T p 2 k + T q 2 k) * (T p r 2 + T q r 2) + (T p 3 k + T q 3 k) * (T p r 3 + T q r 3) := by
  have H := h.left (E p + E q) (E r)
  simp only [tm_add_left, tm_add_right, tm_E_E] at H
  have H2 := congrFun H k
  simp only [tm_E_right, tm_E_left, Fin.sum_univ_four, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at H2
  linear_combination H2

theorem a_0_0_0 (h : Table4 T) : T 0 0 0 = 1 :=
  (congrFun (h.row0 0) 0).trans (by decide)

theorem a_0_0_1 (h : Table4 T) : T 0 0 1 = 0 :=
  (congrFun (h.row0 0) 1).trans (by decide)

theorem a_0_0_2 (h : Table4 T) : T 0 0 2 = 0 :=
  (congrFun (h.row0 0) 2).trans (by decide)

theorem a_0_0_3 (h : Table4 T) : T 0 0 3 = 0 :=
  (congrFun (h.row0 0) 3).trans (by decide)

theorem a_0_1_0 (h : Table4 T) : T 0 1 0 = 0 :=
  (congrFun (h.row0 1) 0).trans (by decide)

theorem a_0_1_1 (h : Table4 T) : T 0 1 1 = 1 :=
  (congrFun (h.row0 1) 1).trans (by decide)

theorem a_0_1_2 (h : Table4 T) : T 0 1 2 = 0 :=
  (congrFun (h.row0 1) 2).trans (by decide)

theorem a_0_1_3 (h : Table4 T) : T 0 1 3 = 0 :=
  (congrFun (h.row0 1) 3).trans (by decide)

theorem a_0_2_0 (h : Table4 T) : T 0 2 0 = 0 :=
  (congrFun (h.row0 2) 0).trans (by decide)

theorem a_0_2_1 (h : Table4 T) : T 0 2 1 = 0 :=
  (congrFun (h.row0 2) 1).trans (by decide)

theorem a_0_2_2 (h : Table4 T) : T 0 2 2 = 1 :=
  (congrFun (h.row0 2) 2).trans (by decide)

theorem a_0_2_3 (h : Table4 T) : T 0 2 3 = 0 :=
  (congrFun (h.row0 2) 3).trans (by decide)

theorem a_0_3_0 (h : Table4 T) : T 0 3 0 = 0 :=
  (congrFun (h.row0 3) 0).trans (by decide)

theorem a_0_3_1 (h : Table4 T) : T 0 3 1 = 0 :=
  (congrFun (h.row0 3) 1).trans (by decide)

theorem a_0_3_2 (h : Table4 T) : T 0 3 2 = 0 :=
  (congrFun (h.row0 3) 2).trans (by decide)

theorem a_0_3_3 (h : Table4 T) : T 0 3 3 = 1 :=
  (congrFun (h.row0 3) 3).trans (by decide)

theorem a_1_0_0 (h : Table4 T) : T 1 0 0 = 0 :=
  (congrFun (h.col0 1) 0).trans (by decide)

theorem a_1_0_1 (h : Table4 T) : T 1 0 1 = 1 :=
  (congrFun (h.col0 1) 1).trans (by decide)

theorem a_1_0_2 (h : Table4 T) : T 1 0 2 = 0 :=
  (congrFun (h.col0 1) 2).trans (by decide)

theorem a_1_0_3 (h : Table4 T) : T 1 0 3 = 0 :=
  (congrFun (h.col0 1) 3).trans (by decide)

theorem a_1_1_0 (h : Table4 T) : T 1 1 0 = -1 :=
  (congrFun (h.old 1 1 (by decide) (by decide)) 0).trans (by decide)

theorem a_1_1_1 (h : Table4 T) : T 1 1 1 = 0 :=
  (congrFun (h.old 1 1 (by decide) (by decide)) 1).trans (by decide)

theorem a_1_1_2 (h : Table4 T) : T 1 1 2 = 0 :=
  (congrFun (h.old 1 1 (by decide) (by decide)) 2).trans (by decide)

theorem a_1_1_3 (h : Table4 T) : T 1 1 3 = 0 :=
  (congrFun (h.old 1 1 (by decide) (by decide)) 3).trans (by decide)

theorem a_1_2_0 (h : Table4 T) : T 1 2 0 = 0 :=
  (congrFun (h.copy 1 (by decide)) 0).trans (by decide)

theorem a_1_2_1 (h : Table4 T) : T 1 2 1 = 0 :=
  (congrFun (h.copy 1 (by decide)) 1).trans (by decide)

theorem a_1_2_2 (h : Table4 T) : T 1 2 2 = 0 :=
  (congrFun (h.copy 1 (by decide)) 2).trans (by decide)

theorem a_1_2_3 (h : Table4 T) : T 1 2 3 = 1 :=
  (congrFun (h.copy 1 (by decide)) 3).trans (by decide)

theorem a_2_0_0 (h : Table4 T) : T 2 0 0 = 0 :=
  (congrFun (h.col0 2) 0).trans (by decide)

theorem a_2_0_1 (h : Table4 T) : T 2 0 1 = 0 :=
  (congrFun (h.col0 2) 1).trans (by decide)

theorem a_2_0_2 (h : Table4 T) : T 2 0 2 = 1 :=
  (congrFun (h.col0 2) 2).trans (by decide)

theorem a_2_0_3 (h : Table4 T) : T 2 0 3 = 0 :=
  (congrFun (h.col0 2) 3).trans (by decide)

theorem a_2_1_0 (h : Table4 T) : T 2 1 0 = 0 :=
  (congrFun (h.rev 1 (by decide)) 0).trans (by decide)

theorem a_2_1_1 (h : Table4 T) : T 2 1 1 = 0 :=
  (congrFun (h.rev 1 (by decide)) 1).trans (by decide)

theorem a_2_1_2 (h : Table4 T) : T 2 1 2 = 0 :=
  (congrFun (h.rev 1 (by decide)) 2).trans (by decide)

theorem a_2_1_3 (h : Table4 T) : T 2 1 3 = -1 :=
  (congrFun (h.rev 1 (by decide)) 3).trans (by decide)

theorem a_2_2_0 (h : Table4 T) : T 2 2 0 = -1 :=
  (congrFun h.half 0).trans (by decide)

theorem a_2_2_1 (h : Table4 T) : T 2 2 1 = 0 :=
  (congrFun h.half 1).trans (by decide)

theorem a_2_2_2 (h : Table4 T) : T 2 2 2 = 0 :=
  (congrFun h.half 2).trans (by decide)

theorem a_2_2_3 (h : Table4 T) : T 2 2 3 = 0 :=
  (congrFun h.half 3).trans (by decide)

theorem a_3_0_0 (h : Table4 T) : T 3 0 0 = 0 :=
  (congrFun (h.col0 3) 0).trans (by decide)

theorem a_3_0_1 (h : Table4 T) : T 3 0 1 = 0 :=
  (congrFun (h.col0 3) 1).trans (by decide)

theorem a_3_0_2 (h : Table4 T) : T 3 0 2 = 0 :=
  (congrFun (h.col0 3) 2).trans (by decide)

theorem a_3_0_3 (h : Table4 T) : T 3 0 3 = 1 :=
  (congrFun (h.col0 3) 3).trans (by decide)

theorem a_1_3_0 (h : Table4 T) : T 1 3 0 = 0 := by
  have I0 := leftC h 0 1 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_0 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_1_3_1 (h : Table4 T) : T 1 3 1 = 0 := by
  have I0 := leftC h 0 1 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_1 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_1 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_1_3_2 (h : Table4 T) : T 1 3 2 = -1 := by
  have I0 := leftC h 0 1 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_2 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_2 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_1_3_3 (h : Table4 T) : T 1 3 3 = 0 := by
  have I0 := leftC h 0 1 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_3 h, a_1_0_0 h, a_1_0_1 h,
      a_1_0_2 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h, a_1_2_1 h,
      a_1_2_2 h, a_1_2_3 h, a_2_2_3 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_2_3_0 (h : Table4 T) : T 2 3 0 = 0 := by
  have I0 := leftC h 0 2 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_1_1_0 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination (1) * I0

theorem a_2_3_1 (h : Table4 T) : T 2 3 1 = 1 := by
  have I0 := leftC h 0 2 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_1 h, a_1_1_1 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination (1) * I0

theorem a_2_3_2 (h : Table4 T) : T 2 3 2 = 0 := by
  have I0 := leftC h 0 2 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_2 h, a_1_1_2 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination (1) * I0

theorem a_2_3_3 (h : Table4 T) : T 2 3 3 = 0 := by
  have I0 := leftC h 0 2 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_2_1 h, a_0_2_2 h, a_0_2_3 h, a_0_3_3 h, a_1_1_3 h, a_2_0_0 h,
      a_2_0_1 h, a_2_0_2 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h, a_2_2_0 h,
      a_2_2_1 h, a_2_2_2 h, a_2_2_3 h] at I0
  linear_combination (1) * I0

theorem a_3_1_0 (h : Table4 T) : T 3 1 0 = 0 := by
  have I0 := leftC h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I0
  have I1 := leftC h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I1
  have I2 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I2
  have I3 := leftC h 1 3 1 1
  simp only [a_0_1_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_1 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_1 h, a_3_0_1 h] at I3
  have I4 := leftC h 2 3 1 2
  simp only [a_0_1_2 h, a_1_1_2 h, a_2_0_2 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h,
      a_2_2_0 h, a_2_2_1 h, a_2_2_2 h, a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h,
      a_3_0_2 h] at I4
  have H : (2 : ℤ) * T 3 1 0 = 2 * 0 := by
    linear_combination (1) * I0 + (1) * I1 + ((-1 : ℤ)) * I2 + ((-1 : ℤ)) * I3 + ((-1 : ℤ)) * I4
  omega

theorem a_3_2_0 (h : Table4 T) : T 3 2 0 = 0 := by
  have I0 := leftC h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I0
  have I1 := leftC h 0 3 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_2 h, a_2_2_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I1
  have I2 := leftC h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h] at I2
  have I3 := leftC h 1 3 2 1
  simp only [a_0_2_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_1 h,
      a_3_0_1 h, a_3_1_0 h] at I3
  have I4 := leftC h 2 3 2 2
  simp only [a_0_2_2 h, a_1_2_2 h, a_2_0_2 h, a_2_1_2 h, a_2_2_0 h, a_2_2_1 h, a_2_2_2 h,
      a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h, a_3_0_2 h] at I4
  have H : (2 : ℤ) * T 3 2 0 = 2 * 0 := by
    linear_combination (1) * I0 + (1) * I1 + ((-1 : ℤ)) * I2 + ((-1 : ℤ)) * I3 + ((-1 : ℤ)) * I4
  omega

theorem a_3_3_0 (h : Table4 T) : T 3 3 0 = -1 := by
  have I0 := leftC h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I0
  have I1 := leftC h 0 3 3 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_2 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_2 h, a_2_3_2 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I1
  have I2 := leftC h 0 3 3 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_3 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_3 h, a_2_3_3 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h] at I2
  have I3 := leftC h 1 3 3 1
  simp only [a_0_3_1 h, a_1_0_1 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_1 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_3_1 h, a_3_0_1 h, a_3_1_0 h] at I3
  have I4 := leftC h 2 3 3 2
  simp only [a_0_3_2 h, a_1_3_2 h, a_2_0_2 h, a_2_1_2 h, a_2_2_0 h, a_2_2_1 h, a_2_2_2 h,
      a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h, a_3_0_2 h, a_3_2_0 h] at I4
  have H : (2 : ℤ) * T 3 3 0 = 2 * -1 := by
    linear_combination (1) * I0 + (1) * I1 + ((-1 : ℤ)) * I2 + ((-1 : ℤ)) * I3 + ((-1 : ℤ)) * I4
  omega

theorem a_3_3_3 (h : Table4 T) : T 3 3 3 = 0 := by
  have I0 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h] at I0
  have I1 := leftC h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h] at I1
  have I2 := leftC h 1 3 2 3
  simp only [a_0_2_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h] at I2
  have I3 := leftC h 2 3 1 3
  simp only [a_0_1_3 h, a_1_1_3 h, a_2_0_3 h, a_2_1_0 h, a_2_1_1 h, a_2_1_2 h, a_2_1_3 h,
      a_2_2_0 h, a_2_2_1 h, a_2_2_2 h, a_2_2_3 h, a_2_3_0 h, a_2_3_1 h, a_2_3_2 h, a_2_3_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h] at I3
  have H : (2 : ℤ) * T 3 3 3 = 2 * 0 := by
    linear_combination ((-1 : ℤ)) * I0 + (1) * I1 + ((-1 : ℤ)) * I2 + (1) * I3
  omega

theorem a_3_1_1 (h : Table4 T) : T 3 1 1 = 0 := by
  have I0 := leftC h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I0
  have I1 := leftC h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h, a_3_3_3 h] at I1
  have I2 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_3_0 h, a_3_3_3 h] at I2
  have I3 := leftC h 0 3 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_0 h, a_2_2_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I3
  have I4 := leftC h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I4
  have I5 := leftC h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I5
  have I6 := leftC h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_3_0 h, a_3_3_3 h] at I6
  have I7 := leftC h 1 3 2 0
  simp only [a_0_2_0 h, a_1_0_0 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_0 h,
      a_3_0_0 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I7
  have I8 := leftC h 1 3 2 3
  simp only [a_0_2_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_0 h,
      a_1_2_1 h, a_1_2_2 h, a_1_2_3 h, a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_2_3 h,
      a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I8
  have H : (4 : ℤ) * T 3 1 1 = 4 * 0 := by
    linear_combination (-T 3 2 3 - T 3 3 2) * I0 + ((-1 : ℤ) + T 3 2 1) * I1 + (T 3 3 1) * I2 +
        (-T 3 1 1 - T 3 1 3 - T 3 2 2) * I3 + (1 - T 3 1 2) * I4 + (-2) * I5 + (-T 3 1 3) * I6 +
        (T 3 1 1 + T 3 2 2) * I7 + (2) * I8
  omega

theorem a_3_1_2 (h : Table4 T) : T 3 1 2 = 1 := by
  have I0 := leftC h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_2_0 h, a_3_3_0 h,
      a_3_3_3 h] at I0
  have I1 := leftC h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I1
  have I2 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I2
  have I3 := leftC h 0 3 2 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_1 h, a_2_2_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_1 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I3
  have I4 := leftC h 0 3 2 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_2 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_2 h, a_2_2_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I4
  have I5 := leftC h 0 3 2 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_3 h, a_2_2_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I5
  have I6 := leftC h 0 3 3 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_1 h, a_0_2_1 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_1 h, a_2_3_1 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_1_1 h, a_3_3_0 h, a_3_3_3 h] at I6
  have I7 := leftC h 0 3 3 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_3 h, a_0_2_3 h, a_0_3_0 h,
      a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_3_3 h, a_2_3_3 h, a_3_0_0 h, a_3_0_1 h, a_3_0_2 h,
      a_3_0_3 h, a_3_3_0 h, a_3_3_3 h] at I7
  have I8 := leftC h 1 3 1 3
  simp only [a_0_1_3 h, a_1_0_3 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_3 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_3 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h,
      a_3_3_0 h, a_3_3_3 h] at I8
  have H : (4 : ℤ) * T 3 1 2 = 4 * 1 := by
    linear_combination (2 * T 3 1 3 + T 3 3 1) * I0 + (-T 3 2 1) * I1 + (2) * I2 + (-T 3 2 2) *
        I3 + (T 3 2 1) * I4 + (T 3 3 1) * I5 + (-T 3 2 3) * I6 + ((-1 : ℤ)) * I7 + (-2) * I8
  omega

theorem a_3_1_3 (h : Table4 T) : T 3 1 3 = 0 := by
  have I0 := leftC h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_3_0 h,
      a_3_3_3 h] at I0
  have I1 := leftC h 1 3 1 2
  simp only [a_0_1_2 h, a_1_0_2 h, a_1_1_0 h, a_1_1_1 h, a_1_1_2 h, a_1_1_3 h, a_1_2_2 h,
      a_1_3_0 h, a_1_3_1 h, a_1_3_2 h, a_1_3_3 h, a_2_1_2 h, a_3_0_2 h, a_3_1_0 h, a_3_1_1 h,
      a_3_1_2 h, a_3_3_0 h, a_3_3_3 h] at I1
  have H : (2 : ℤ) * T 3 1 3 = 2 * 0 := by
    linear_combination ((-1 : ℤ)) * I0 + (1) * I1
  omega

theorem a_3_3_1 (h : Table4 T) : T 3 3 1 = 0 := by
  have I0 := leftC h 0 3 1 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_0 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_0 h, a_2_1_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_2_0 h, a_3_3_0 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_3_2_1 (h : Table4 T) : T 3 2 1 = -1 := by
  have I0 := leftC h 0 3 1 1
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_1 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_1 h, a_2_1_1 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_3_2_2 (h : Table4 T) : T 3 2 2 = 0 := by
  have I0 := leftC h 0 3 1 2
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_2 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_2 h, a_2_1_2 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℤ)) * I0

theorem a_3_2_3 (h : Table4 T) : T 3 2 3 = 0 := by
  have I0 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  have I1 := leftC h 0 3 2 0
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_2_0 h, a_0_2_1 h,
      a_0_2_2 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_2_0 h, a_2_2_0 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_2_0 h, a_3_2_1 h, a_3_2_2 h,
      a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I1
  have H : (2 : ℤ) * T 3 2 3 = 2 * 0 := by
    linear_combination ((-1 : ℤ)) * I0 + (1) * I1
  omega

theorem a_3_3_2 (h : Table4 T) : T 3 3 2 = 0 := by
  have I0 := leftC h 0 3 1 3
  simp only [a_0_0_0 h, a_0_0_1 h, a_0_0_2 h, a_0_0_3 h, a_0_1_0 h, a_0_1_1 h, a_0_1_2 h,
      a_0_1_3 h, a_0_2_3 h, a_0_3_0 h, a_0_3_1 h, a_0_3_2 h, a_0_3_3 h, a_1_1_3 h, a_2_1_3 h,
      a_3_0_0 h, a_3_0_1 h, a_3_0_2 h, a_3_0_3 h, a_3_1_0 h, a_3_1_1 h, a_3_1_2 h, a_3_1_3 h,
      a_3_2_3 h, a_3_3_0 h, a_3_3_1 h, a_3_3_3 h] at I0
  linear_combination ((-1 : ℤ)) * I0

/-- **F — the table is forced.** -/
theorem table4_forced (h : Table4 T) (i j : Fin 4) : T i j = cdT4 i j := by
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k
  exacts [(a_0_0_0 h).trans (by decide),
    (a_0_0_1 h).trans (by decide),
    (a_0_0_2 h).trans (by decide),
    (a_0_0_3 h).trans (by decide),
    (a_0_1_0 h).trans (by decide),
    (a_0_1_1 h).trans (by decide),
    (a_0_1_2 h).trans (by decide),
    (a_0_1_3 h).trans (by decide),
    (a_0_2_0 h).trans (by decide),
    (a_0_2_1 h).trans (by decide),
    (a_0_2_2 h).trans (by decide),
    (a_0_2_3 h).trans (by decide),
    (a_0_3_0 h).trans (by decide),
    (a_0_3_1 h).trans (by decide),
    (a_0_3_2 h).trans (by decide),
    (a_0_3_3 h).trans (by decide),
    (a_1_0_0 h).trans (by decide),
    (a_1_0_1 h).trans (by decide),
    (a_1_0_2 h).trans (by decide),
    (a_1_0_3 h).trans (by decide),
    (a_1_1_0 h).trans (by decide),
    (a_1_1_1 h).trans (by decide),
    (a_1_1_2 h).trans (by decide),
    (a_1_1_3 h).trans (by decide),
    (a_1_2_0 h).trans (by decide),
    (a_1_2_1 h).trans (by decide),
    (a_1_2_2 h).trans (by decide),
    (a_1_2_3 h).trans (by decide),
    (a_1_3_0 h).trans (by decide),
    (a_1_3_1 h).trans (by decide),
    (a_1_3_2 h).trans (by decide),
    (a_1_3_3 h).trans (by decide),
    (a_2_0_0 h).trans (by decide),
    (a_2_0_1 h).trans (by decide),
    (a_2_0_2 h).trans (by decide),
    (a_2_0_3 h).trans (by decide),
    (a_2_1_0 h).trans (by decide),
    (a_2_1_1 h).trans (by decide),
    (a_2_1_2 h).trans (by decide),
    (a_2_1_3 h).trans (by decide),
    (a_2_2_0 h).trans (by decide),
    (a_2_2_1 h).trans (by decide),
    (a_2_2_2 h).trans (by decide),
    (a_2_2_3 h).trans (by decide),
    (a_2_3_0 h).trans (by decide),
    (a_2_3_1 h).trans (by decide),
    (a_2_3_2 h).trans (by decide),
    (a_2_3_3 h).trans (by decide),
    (a_3_0_0 h).trans (by decide),
    (a_3_0_1 h).trans (by decide),
    (a_3_0_2 h).trans (by decide),
    (a_3_0_3 h).trans (by decide),
    (a_3_1_0 h).trans (by decide),
    (a_3_1_1 h).trans (by decide),
    (a_3_1_2 h).trans (by decide),
    (a_3_1_3 h).trans (by decide),
    (a_3_2_0 h).trans (by decide),
    (a_3_2_1 h).trans (by decide),
    (a_3_2_2 h).trans (by decide),
    (a_3_2_3 h).trans (by decide),
    (a_3_3_0 h).trans (by decide),
    (a_3_3_1 h).trans (by decide),
    (a_3_3_2 h).trans (by decide),
    (a_3_3_3 h).trans (by decide)]

end HHTable

/-- The table of a product on `HH`. -/
def tableOf4 (mul : HH → HH → HH) (i j : Fin 4) : Fin 4 → ℤ := coH (mul (ofCoH (E i)) (ofCoH (E j)))

theorem eH_zero : ofCoH (E 0) = ⟨oneCC, 0⟩ := by decide

theorem eH_two : ofCoH (E 2) = ⟨0, oneCC⟩ := by decide

theorem eH_lo (i : Fin 4) (hi : i.val < 2) : ofCoH (E i) = ⟨(ofCoH (E i)).re, 0⟩ := by
  fin_cases i <;> first | decide | exact absurd hi (by decide)

theorem table4_of {mul : HH → HH → HH} (hd : Demands oneCC mul) (hl : LeftFloor mul) :
    HHTable.Table4 (tableOf4 mul) := by
  have key : ∀ u v, tm (tableOf4 mul) u v = coH (mul (ofCoH u) (ofCoH v)) := by
    intro u v
    rw [expand coH ofCoH ofCoH_coH mul hd.add_left hd.add_right, coH_ofCoH, coH_ofCoH]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [key, ofCoH_coH]
    rw [hl]
  · intro j
    show coH (mul (ofCoH (E 0)) (ofCoH (E j))) = E j
    rw [eH_zero, hd.unit_left, coH_ofCoH]
  · intro i
    show coH (mul (ofCoH (E i)) (ofCoH (E 0))) = E i
    rw [eH_zero, hd.unit_right, coH_ofCoH]
  · intro i j hi hj
    show coH (mul (ofCoH (E i)) (ofCoH (E j))) = coH (ofCoH (E i) * ofCoH (E j))
    rw [eH_lo i hi, eH_lo j hj, hd.old_half, cd_old_half]
  · intro i hi
    show coH (mul (ofCoH (E i)) (ofCoH (E 2))) = coH (ofCoH (E i) * ofCoH (E 2))
    rw [eH_lo i hi, eH_two, hd.copy, cd_copy oneCC oneCC_mul]
  · intro j hj
    show coH (mul (ofCoH (E 2)) (ofCoH (E j))) = coH (ofCoH (E 2) * ofCoH (E j))
    rw [eH_lo j hj, eH_two, hd.reverses, cd_reverses oneCC oneCC_mul]
  · show coH (mul (ofCoH (E 2)) (ofCoH (E 2))) = coH (ofCoH (E 2) * ofCoH (E 2))
    rw [eH_two, hd.half_turn, cd_half_turn oneCC oneCC_mul conj_oneCC]

/-- **F — THE PRODUCT IS FORCED AT THE QUATERNION RUNG.** A product on `HH = CD CC`,
    additive in each
argument, with `⟨1, 0⟩` a two-sided unit, the old half multiplying as `CC`, the new half the copy,
    the
new unit squaring to the half-turn, crossing the new unit reversing what crosses, and the left
pairwise floor `(x·x)·y = x·(x·y)`, is the doubling product. -/
theorem the_product_is_forced_HH (mul : HH → HH → HH) (hd : Demands oneCC mul)
    (hl : LeftFloor mul) : ∀ x y, mul x y = x * y := by
  intro x y
  have hT := HHTable.table4_forced (table4_of hd hl)
  have e1 := expand coH ofCoH ofCoH_coH mul hd.add_left hd.add_right x y
  have e2 := expand coH ofCoH ofCoH_coH (fun a b : HH => a * b) (fun a b c => add_mul a b c)
    (fun a b c => mul_add a b c) x y
  have hc : coH (mul x y) = coH (x * y) := by
    rw [e1, e2]
    congr 1
    funext i j
    exact hT i j
  rw [← ofCoH_coH (mul x y), hc, ofCoH_coH]

/-! ## §4 — the octonion rung: the two floors force the product -/

/-- Coordinates on `OO`. -/
def coO : OO →+ (Fin 8 → ℤ) where
  toFun x := ![x.re.re.re, x.re.re.im, x.re.im.re, x.re.im.im,
    x.im.re.re, x.im.re.im, x.im.im.re, x.im.im.im]
  map_zero' := by funext k; fin_cases k <;> rfl
  map_add' x y := by funext k; fin_cases k <;> rfl

/-- The element of `OO` with given coordinates. -/
def ofCoO : (Fin 8 → ℤ) →+ OO where
  toFun v := ⟨⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩⟩, ⟨⟨v 4, v 5⟩, ⟨v 6, v 7⟩⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofCoO_coO (x : OO) : ofCoO (coO x) = x := rfl

theorem coO_ofCoO (v : Fin 8 → ℤ) : coO (ofCoO v) = v := by
  funext k; fin_cases k <;> rfl

/-- The table of the doubling product on `OO`. -/
def cdT8 (i j : Fin 8) : Fin 8 → ℤ := coO (ofCoO (E i) * ofCoO (E j))

namespace OOTable

/-- What the demands and the two floors say about a table on `Fin 8`. -/
structure Table8 (T : Fin 8 → Fin 8 → Fin 8 → ℤ) : Prop where
  left : ∀ u v, tm T (tm T u u) v = tm T u (tm T u v)
  right : ∀ u v, tm T (tm T v u) u = tm T v (tm T u u)
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 8, i.val < 4 → j.val < 4 → T i j = cdT8 i j
  copy : ∀ i : Fin 8, i.val < 4 → T i 4 = cdT8 i 4
  rev : ∀ j : Fin 8, j.val < 4 → T 4 j = cdT8 4 j
  half : T 4 4 = cdT8 4 4

variable {T : Fin 8 → Fin 8 → Fin 8 → ℤ}

/-- Left multiplication by a unit `a` with `T a a = −e₀` undoes itself up to sign. -/
theorem inv_left (h : Table8 T) {a : Fin 8} (ha : T a a = -E 0) (w : Fin 8 → ℤ) :
    tm T (E a) (tm T (E a) w) = -w := by
  rw [← h.left (E a) w, tm_E_E, ha, tm_neg_left, tm_unit_left T 0 h.row0]

/-- Right multiplication by a unit `a` with `T a a = −e₀` undoes itself up to sign. -/
theorem inv_right (h : Table8 T) {a : Fin 8} (ha : T a a = -E 0) (w : Fin 8 → ℤ) :
    tm T (tm T w (E a)) (E a) = -w := by
  rw [h.right (E a) w, tm_E_E, ha, tm_neg_right, tm_unit_right T 0 h.col0]

theorem p_1_1 (h : Table8 T) : T 1 1 = -E 0 :=
  (h.old 1 1 (by decide) (by decide)).trans (by decide)

theorem p_1_2 (h : Table8 T) : T 1 2 = E 3 :=
  (h.old 1 2 (by decide) (by decide)).trans (by decide)

theorem p_1_3 (h : Table8 T) : T 1 3 = -E 2 :=
  (h.old 1 3 (by decide) (by decide)).trans (by decide)

theorem p_1_4 (h : Table8 T) : T 1 4 = E 5 :=
  (h.copy 1 (by decide)).trans (by decide)

theorem p_2_1 (h : Table8 T) : T 2 1 = -E 3 :=
  (h.old 2 1 (by decide) (by decide)).trans (by decide)

theorem p_2_2 (h : Table8 T) : T 2 2 = -E 0 :=
  (h.old 2 2 (by decide) (by decide)).trans (by decide)

theorem p_2_3 (h : Table8 T) : T 2 3 = E 1 :=
  (h.old 2 3 (by decide) (by decide)).trans (by decide)

theorem p_2_4 (h : Table8 T) : T 2 4 = E 6 :=
  (h.copy 2 (by decide)).trans (by decide)

theorem p_3_1 (h : Table8 T) : T 3 1 = E 2 :=
  (h.old 3 1 (by decide) (by decide)).trans (by decide)

theorem p_3_2 (h : Table8 T) : T 3 2 = -E 1 :=
  (h.old 3 2 (by decide) (by decide)).trans (by decide)

theorem p_3_3 (h : Table8 T) : T 3 3 = -E 0 :=
  (h.old 3 3 (by decide) (by decide)).trans (by decide)

theorem p_3_4 (h : Table8 T) : T 3 4 = E 7 :=
  (h.copy 3 (by decide)).trans (by decide)

theorem p_4_1 (h : Table8 T) : T 4 1 = -E 5 :=
  (h.rev 1 (by decide)).trans (by decide)

theorem p_4_2 (h : Table8 T) : T 4 2 = -E 6 :=
  (h.rev 2 (by decide)).trans (by decide)

theorem p_4_3 (h : Table8 T) : T 4 3 = -E 7 :=
  (h.rev 3 (by decide)).trans (by decide)

theorem p_4_4 (h : Table8 T) : T 4 4 = -E 0 :=
  h.half.trans (by decide)

theorem p_1_5 (h : Table8 T) : T 1 5 = -E 4 := by
  have I := h.left (E 0 + E 1) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_4 h] at I
  linear_combination -I

theorem p_2_6 (h : Table8 T) : T 2 6 = -E 4 := by
  have I := h.left (E 0 + E 2) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_4 h] at I
  linear_combination -I

theorem p_3_7 (h : Table8 T) : T 3 7 = -E 4 := by
  have I := h.left (E 0 + E 3) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_3_3 h, p_3_4 h] at I
  linear_combination -I

theorem p_4_5 (h : Table8 T) : T 4 5 = E 1 := by
  have I := h.left (E 0 + E 4) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_4_1 h, p_4_4 h] at I
  linear_combination I

theorem p_4_6 (h : Table8 T) : T 4 6 = E 2 := by
  have I := h.left (E 0 + E 4) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_4_2 h, p_4_4 h] at I
  linear_combination I

theorem p_4_7 (h : Table8 T) : T 4 7 = E 3 := by
  have I := h.left (E 0 + E 4) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_4_3 h, p_4_4 h] at I
  linear_combination I

theorem p_1_6 (h : Table8 T) : T 1 6 = -E 7 := by
  have I := h.left (E 1 + E 4) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_1_1 h,
      p_1_2 h, p_1_3 h, p_1_4 h, p_4_1 h, p_4_2 h, p_4_3 h, p_4_4 h, p_4_6 h] at I
  linear_combination I

theorem p_1_7 (h : Table8 T) : T 1 7 = E 6 := by
  have I := h.left (E 0 + E 1) (E 6)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_1_1 h, p_1_6 h] at I
  linear_combination I

theorem p_2_5 (h : Table8 T) : T 2 5 = E 7 := by
  have I := h.left (E 1 + E 2) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, p_1_1 h, p_1_2 h, p_1_4 h,
      p_1_5 h, p_1_6 h, p_2_1 h, p_2_2 h, p_2_4 h, p_2_6 h] at I
  linear_combination -I

theorem p_2_7 (h : Table8 T) : T 2 7 = -E 5 := by
  have I := h.left (E 0 + E 2) (E 5)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_5 h] at I
  linear_combination -I

theorem p_3_5 (h : Table8 T) : T 3 5 = -E 6 := by
  have I := h.left (E 1 + E 3) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, p_1_1 h, p_1_3 h, p_1_4 h,
      p_1_5 h, p_1_7 h, p_3_1 h, p_3_3 h, p_3_4 h, p_3_7 h] at I
  linear_combination -I

theorem p_3_6 (h : Table8 T) : T 3 6 = E 5 := by
  have I := h.left (E 0 + E 3) (E 5)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_3_3 h, p_3_5 h] at I
  linear_combination I

theorem p_5_1 (h : Table8 T) : T 5 1 = E 4 := by
  have I := h.right (E 0 + E 1) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_1_1 h, p_4_1 h] at I
  linear_combination -I

theorem p_6_2 (h : Table8 T) : T 6 2 = E 4 := by
  have I := h.right (E 0 + E 2) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_2_2 h, p_4_2 h] at I
  linear_combination -I

theorem p_7_3 (h : Table8 T) : T 7 3 = E 4 := by
  have I := h.right (E 0 + E 3) (E 4)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_3_3 h, p_4_3 h] at I
  linear_combination -I

theorem p_5_4 (h : Table8 T) : T 5 4 = -E 1 := by
  have I := h.right (E 0 + E 4) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_1_4 h, p_4_4 h] at I
  linear_combination I

theorem p_5_5 (h : Table8 T) : T 5 5 = -E 0 := by
  have I := h.left (E 0 + E 5) (E 1)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_5_1 h, p_5_4 h] at I
  have J : tm T (T 5 5) (E 1) = -E 1 := by
    linear_combination I
  have K := inv_right h (p_1_1 h) (T 5 5)
  rw [J] at K
  simp only [tm_neg_left, tm_E_E, p_1_1 h] at K
  linear_combination K

theorem p_6_4 (h : Table8 T) : T 6 4 = -E 2 := by
  have I := h.right (E 0 + E 4) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_2_4 h, p_4_4 h] at I
  linear_combination I

theorem p_6_6 (h : Table8 T) : T 6 6 = -E 0 := by
  have I := h.left (E 0 + E 6) (E 2)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_6_2 h, p_6_4 h] at I
  have J : tm T (T 6 6) (E 2) = -E 2 := by
    linear_combination I
  have K := inv_right h (p_2_2 h) (T 6 6)
  rw [J] at K
  simp only [tm_neg_left, tm_E_E, p_2_2 h] at K
  linear_combination K

theorem p_7_4 (h : Table8 T) : T 7 4 = -E 3 := by
  have I := h.right (E 0 + E 4) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_3_4 h, p_4_4 h] at I
  linear_combination I

theorem p_7_7 (h : Table8 T) : T 7 7 = -E 0 := by
  have I := h.left (E 0 + E 7) (E 3)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_7_3 h, p_7_4 h] at I
  have J : tm T (T 7 7) (E 3) = -E 3 := by
    linear_combination I
  have K := inv_right h (p_3_3 h) (T 7 7)
  rw [J] at K
  simp only [tm_neg_left, tm_E_E, p_3_3 h] at K
  linear_combination K

theorem p_7_5 (h : Table8 T) : T 7 5 = -E 2 := by
  have I := h.right (E 0 + E 5) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_2_5 h, p_5_5 h] at I
  linear_combination I

theorem p_7_2 (h : Table8 T) : T 7 2 = E 5 := by
  have I := h.left (E 0 + E 7) (E 5)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_7_5 h, p_7_7 h] at I
  linear_combination I

theorem p_7_1 (h : Table8 T) : T 7 1 = -E 6 := by
  have I := h.left (E 1 + E 7) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, p_1_1 h, p_1_2 h, p_1_3 h,
      p_1_5 h, p_1_7 h, p_6_2 h, p_7_2 h, p_7_3 h, p_7_5 h, p_7_7 h] at I
  have J : tm T (T 7 1) (E 2) = -E 4 := by
    linear_combination I
  have K := inv_right h (p_2_2 h) (T 7 1)
  rw [J] at K
  simp only [tm_neg_left, tm_E_E, p_4_2 h] at K
  linear_combination K

theorem p_7_6 (h : Table8 T) : T 7 6 = E 1 := by
  have I := h.left (E 0 + E 7) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_7_1 h, p_7_7 h] at I
  linear_combination I

theorem p_6_1 (h : Table8 T) : T 6 1 = E 7 := by
  have I := h.right (E 0 + E 1) (E 7)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_1_1 h, p_7_1 h] at I
  linear_combination -I

theorem p_6_7 (h : Table8 T) : T 6 7 = -E 1 := by
  have I := h.left (E 0 + E 6) (E 1)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_6_1 h, p_6_6 h] at I
  linear_combination -I

theorem p_6_3 (h : Table8 T) : T 6 3 = -E 5 := by
  have I := h.left (E 1 + E 6) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, p_1_1 h, p_1_2 h, p_1_3 h,
      p_1_4 h, p_1_6 h, p_6_1 h, p_6_2 h, p_6_4 h, p_6_6 h] at I
  linear_combination -I

theorem p_6_5 (h : Table8 T) : T 6 5 = E 3 := by
  have I := h.left (E 0 + E 6) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_6_3 h, p_6_6 h] at I
  linear_combination I

theorem p_5_2 (h : Table8 T) : T 5 2 = -E 7 := by
  have I := h.right (E 0 + E 2) (E 7)
  simp only [tm_add_left, tm_add_right, tm_neg_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_7_2 h] at I
  linear_combination I

theorem p_5_7 (h : Table8 T) : T 5 7 = E 2 := by
  have I := h.left (E 0 + E 5) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, h.col0,
      p_5_2 h, p_5_5 h] at I
  linear_combination I

theorem p_5_3 (h : Table8 T) : T 5 3 = E 6 := by
  have I := h.left (E 1 + E 5) (E 2)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_neg_right, tm_E_E, h.row0, p_1_1 h,
      p_1_2 h, p_1_3 h, p_1_5 h, p_1_7 h, p_5_1 h, p_5_2 h, p_5_5 h, p_5_7 h] at I
  linear_combination -I

theorem p_5_6 (h : Table8 T) : T 5 6 = -E 3 := by
  have I := h.left (E 0 + E 5) (E 3)
  simp only [tm_add_left, tm_add_right, tm_neg_left, tm_E_E, h.row0, h.col0, p_5_3 h, p_5_5 h] at I
  linear_combination -I

/-- **F — the table is forced.** -/
theorem table8_forced (h : Table8 T) (i j : Fin 8) : T i j = cdT8 i j := by
  fin_cases i <;> fin_cases j
  exacts [(h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.row0 _).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_1_1 h).trans (by decide),
    (p_1_2 h).trans (by decide),
    (p_1_3 h).trans (by decide),
    (p_1_4 h).trans (by decide),
    (p_1_5 h).trans (by decide),
    (p_1_6 h).trans (by decide),
    (p_1_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_2_1 h).trans (by decide),
    (p_2_2 h).trans (by decide),
    (p_2_3 h).trans (by decide),
    (p_2_4 h).trans (by decide),
    (p_2_5 h).trans (by decide),
    (p_2_6 h).trans (by decide),
    (p_2_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_3_1 h).trans (by decide),
    (p_3_2 h).trans (by decide),
    (p_3_3 h).trans (by decide),
    (p_3_4 h).trans (by decide),
    (p_3_5 h).trans (by decide),
    (p_3_6 h).trans (by decide),
    (p_3_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_4_1 h).trans (by decide),
    (p_4_2 h).trans (by decide),
    (p_4_3 h).trans (by decide),
    (p_4_4 h).trans (by decide),
    (p_4_5 h).trans (by decide),
    (p_4_6 h).trans (by decide),
    (p_4_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_5_1 h).trans (by decide),
    (p_5_2 h).trans (by decide),
    (p_5_3 h).trans (by decide),
    (p_5_4 h).trans (by decide),
    (p_5_5 h).trans (by decide),
    (p_5_6 h).trans (by decide),
    (p_5_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_6_1 h).trans (by decide),
    (p_6_2 h).trans (by decide),
    (p_6_3 h).trans (by decide),
    (p_6_4 h).trans (by decide),
    (p_6_5 h).trans (by decide),
    (p_6_6 h).trans (by decide),
    (p_6_7 h).trans (by decide),
    (h.col0 _).trans (by decide),
    (p_7_1 h).trans (by decide),
    (p_7_2 h).trans (by decide),
    (p_7_3 h).trans (by decide),
    (p_7_4 h).trans (by decide),
    (p_7_5 h).trans (by decide),
    (p_7_6 h).trans (by decide),
    (p_7_7 h).trans (by decide)]

end OOTable

/-- The table of a product on `OO`. -/
def tableOf8 (mul : OO → OO → OO) (i j : Fin 8) : Fin 8 → ℤ :=
  coO (mul (ofCoO (E i)) (ofCoO (E j)))

theorem eO_zero : ofCoO (E 0) = ⟨oneHH, 0⟩ := by decide

theorem eO_four : ofCoO (E 4) = ⟨0, oneHH⟩ := by decide

theorem eO_lo (i : Fin 8) (hi : i.val < 4) : ofCoO (E i) = ⟨(ofCoO (E i)).re, 0⟩ := by
  fin_cases i <;> first | decide | exact absurd hi (by decide)

theorem table8_of {mul : OO → OO → OO} (hd : Demands oneHH mul) (hl : LeftFloor mul)
    (hr : RightFloor mul) : OOTable.Table8 (tableOf8 mul) := by
  have key : ∀ u v, tm (tableOf8 mul) u v = coO (mul (ofCoO u) (ofCoO v)) := by
    intro u v
    rw [expand coO ofCoO ofCoO_coO mul hd.add_left hd.add_right, coO_ofCoO, coO_ofCoO]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [key, ofCoO_coO]
    rw [hl]
  · intro u v
    simp only [key, ofCoO_coO]
    rw [hr]
  · intro j
    show coO (mul (ofCoO (E 0)) (ofCoO (E j))) = E j
    rw [eO_zero, hd.unit_left, coO_ofCoO]
  · intro i
    show coO (mul (ofCoO (E i)) (ofCoO (E 0))) = E i
    rw [eO_zero, hd.unit_right, coO_ofCoO]
  · intro i j hi hj
    show coO (mul (ofCoO (E i)) (ofCoO (E j))) = coO (ofCoO (E i) * ofCoO (E j))
    rw [eO_lo i hi, eO_lo j hj, hd.old_half, cd_old_half]
  · intro i hi
    show coO (mul (ofCoO (E i)) (ofCoO (E 4))) = coO (ofCoO (E i) * ofCoO (E 4))
    rw [eO_lo i hi, eO_four, hd.copy, cd_copy oneHH oneHH_mul]
  · intro j hj
    show coO (mul (ofCoO (E 4)) (ofCoO (E j))) = coO (ofCoO (E 4) * ofCoO (E j))
    rw [eO_lo j hj, eO_four, hd.reverses, cd_reverses oneHH oneHH_mul]
  · show coO (mul (ofCoO (E 4)) (ofCoO (E 4))) = coO (ofCoO (E 4) * ofCoO (E 4))
    rw [eO_four, hd.half_turn, cd_half_turn oneHH oneHH_mul conj_oneHH]

/-- **F — THE PRODUCT IS FORCED AT THE OCTONION RUNG.** A product on `OO = CD HH`, additive in each
argument, with `⟨1, 0⟩` a two-sided unit, the old half multiplying as `HH`, the new half the copy,
    the
new unit squaring to the half-turn, crossing the new unit reversing what crosses, and the pairwise
floor on both sides, `(x·x)·y = x·(x·y)` and `(y·x)·x = y·(x·x)`, is the doubling product. -/
theorem the_product_is_forced_OO (mul : OO → OO → OO) (hd : Demands oneHH mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) : ∀ x y, mul x y = x * y := by
  intro x y
  have hT := OOTable.table8_forced (table8_of hd hl hr)
  have e1 := expand coO ofCoO ofCoO_coO mul hd.add_left hd.add_right x y
  have e2 := expand coO ofCoO ofCoO_coO (fun a b : OO => a * b) (fun a b c => add_mul a b c)
    (fun a b c => mul_add a b c) x y
  have hc : coO (mul x y) = coO (x * y) := by
    rw [e1, e2]
    congr 1
    funext i j
    exact hT i j
  rw [← ofCoO_coO (mul x y), hc, ofCoO_coO]

/-! ## §5 — the new unit and its reversal -/

/-- The new unit of the quaternion rung, `⟨0, oneCC⟩ : HH`. -/
def ellH : HH := ⟨0, oneCC⟩

/-- The new unit of the octonion rung, `⟨0, oneHH⟩ : OO`. -/
def ellO : OO := ⟨0, oneHH⟩

/-- **F — the new unit composed with its reversal is the unit** (quaternion rung). -/
theorem ellH_mul_conj : ellH * conj ellH = ⟨oneCC, 0⟩ := by decide

/-- **F — the reversal of the new unit is its negative** (quaternion rung). -/
theorem conj_ellH : conj ellH = -ellH := by decide

/-- **F — hence the new unit squares to the half-turn** (quaternion rung):
`ℓ·ℓ = −(ℓ·conj ℓ) = −1`. -/
theorem ellH_sq : ellH * ellH = -(⟨oneCC, 0⟩ : HH) := by
  rw [← ellH_mul_conj, conj_ellH, mul_neg, neg_neg]

/-- **F — the new unit composed with its reversal is the unit** (octonion rung). -/
theorem ellO_mul_conj : ellO * conj ellO = ⟨oneHH, 0⟩ := by decide

/-- **F — the reversal of the new unit is its negative** (octonion rung). -/
theorem conj_ellO : conj ellO = -ellO := by decide

/-- **F — hence the new unit squares to the half-turn** (octonion rung). -/
theorem ellO_sq : ellO * ellO = -(⟨oneHH, 0⟩ : OO) := by
  rw [← ellO_mul_conj, conj_ellO, mul_neg, neg_neg]

/-- **F — a passage composed with its reversal is real** (quaternion rung): `x·conj x` is the sum of
the squares of the four coordinates of `x`, placed on the unit. -/
theorem mul_conj_HH (x : HH) :
    x * conj x = ⟨⟨x.re.re ^ 2 + x.re.im ^ 2 + x.im.re ^ 2 + x.im.im ^ 2, 0⟩, 0⟩ := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj, re_zero, im_zero] <;> ring

/-- **F — a passage composed with its reversal is real** (octonion rung): `x·conj x` is
`normOO x`, the sum of the squares of the eight coordinates, placed on the unit. -/
theorem mul_conj_OO (x : OO) :
    x * conj x = ⟨⟨⟨RET.Convergence.TheZeroDivisorIsTheBreakCancelling.normOO x, 0⟩, 0⟩, 0⟩ := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [RET.Convergence.TheZeroDivisorIsTheBreakCancelling.normOO, re_mul, im_mul, re_add,
      im_add, re_neg, im_neg, cd_re_sub, cd_im_sub, cd_conj_re, cd_conj_im, int_conj, re_zero,
      im_zero] <;> ring

/-! ## §6 — each demand is load-bearing -/

section Central
variable {A : Type*} [NonUnitalNonAssocRing A]

/-- The **central product** `⟨a, b⟩⟨c, d⟩ = ⟨ac − bd, ad + bc⟩`. -/
def centralMul (x y : CD A) : CD A := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

theorem centralMul_assoc (hA : ∀ a b c : A, a * b * c = a * (b * c)) (x y z : CD A) :
    centralMul (centralMul x y) z = centralMul x (centralMul y z) := by
  unfold centralMul
  ext <;> simp only [mul_sub, sub_mul, mul_add, add_mul, hA] <;> abel

end Central

/-- **F — the central product meets every demand but the reversal** (octonion rung). It is additive
in each argument, has `⟨1, 0⟩` as a two-sided unit, multiplies the old half as `HH`,
    makes the new half
the copy, squares the new unit to the half-turn,
    and satisfies both pairwise floors; crossing the new
unit does not reverse what crosses, and it is not the doubling product. -/
theorem the_central_product_drops_only_the_reversal :
    (∀ x y z : OO, centralMul (x + y) z = centralMul x z + centralMul y z) ∧
    (∀ x y z : OO, centralMul x (y + z) = centralMul x y + centralMul x z) ∧
    (∀ x : OO, centralMul ⟨oneHH, 0⟩ x = x) ∧ (∀ x : OO, centralMul x ⟨oneHH, 0⟩ = x) ∧
    (∀ a c : HH, centralMul (⟨a, 0⟩ : OO) ⟨c, 0⟩ = ⟨a * c, 0⟩) ∧
    (∀ a : HH, centralMul (⟨a, 0⟩ : OO) ⟨0, oneHH⟩ = ⟨0, a⟩) ∧
    centralMul (⟨0, oneHH⟩ : OO) ⟨0, oneHH⟩ = ⟨-oneHH, 0⟩ ∧
    LeftFloor (centralMul : OO → OO → OO) ∧ RightFloor (centralMul : OO → OO → OO) ∧
    ¬ (∀ a : HH, centralMul (⟨0, oneHH⟩ : OO) ⟨a, 0⟩ = ⟨0, conj a⟩) ∧
    ¬ (∀ x y : OO, centralMul x y = x * y) := by
  have hA := RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.quaternions_associate
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; unfold centralMul
    apply CD.ext <;> simp only [re_add, im_add, add_mul] <;> abel
  · intro x y z; unfold centralMul
    apply CD.ext <;> simp only [re_add, im_add, mul_add] <;> abel
  · intro x; unfold centralMul; ext <;> simp [oneHH_mul]
  · intro x; unfold centralMul; ext <;> simp [mul_oneHH]
  · intro a c; unfold centralMul; ext <;> simp
  · intro a; unfold centralMul; ext <;> simp [mul_oneHH]
  · decide
  · intro x y; exact centralMul_assoc hA x x y
  · intro x y; exact centralMul_assoc hA y x x
  · intro h; exact absurd (h ⟨⟨0, 1⟩, 0⟩) (by decide)
  · intro h; exact absurd (h ⟨0, oneHH⟩ ⟨⟨⟨0, 1⟩, 0⟩, 0⟩) (by decide)

/-- The **perturbed product** on `HH`: the doubling product with `e₃·e₃` moved from `−1` to `−2`. -/
def pertH (x y : HH) : HH := x * y + ⟨⟨-(x.im.im * y.im.im), 0⟩, 0⟩

/-- **F — without the floor the demands do not force** (quaternion rung): `pertH` meets every
demand, is not the doubling product, and fails the left floor at `x = e₃`, `y = e₁`. -/
theorem the_floor_is_load_bearing_HH :
    Demands oneCC pertH ∧ ¬ (∀ x y : HH, pertH x y = x * y) ∧ ¬ LeftFloor pertH := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y z; unfold pertH
    rw [add_mul]; ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  · intro x y z; unfold pertH
    rw [mul_add]; ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  · intro x; unfold pertH; rw [cd_unit_left oneCC oneCC_mul mul_oneCC]; ext <;> simp
  · intro x; unfold pertH; rw [cd_unit_right oneCC mul_oneCC conj_oneCC]; ext <;> simp
  · intro a c; unfold pertH; rw [cd_old_half]; ext <;> simp
  · intro a; unfold pertH; rw [cd_copy oneCC oneCC_mul]; ext <;> simp
  · unfold pertH; rw [cd_half_turn oneCC oneCC_mul conj_oneCC]; ext <;> simp [oneCC]
  · intro a; unfold pertH; rw [cd_reverses oneCC oneCC_mul]; ext <;> simp
  · intro h; exact absurd (h ⟨0, ⟨0, 1⟩⟩ ⟨0, ⟨0, 1⟩⟩) (by decide)
  · intro h; exact absurd (h ⟨0, ⟨0, 1⟩⟩ ⟨⟨0, 1⟩, 0⟩) (by decide)

/-- The **perturbed product** on `OO`: the doubling product plus the bilinear correction
`δ(x, y) = −(x₅y₆ − x₆y₅)·e₁ + (x₁y₆ − x₆y₁)·e₅ − (x₁y₅ − x₅y₁)·e₆`. -/
def pertO (x y : OO) : OO :=
  x * y + ⟨⟨⟨0, -(x.im.re.im * y.im.im.re - x.im.im.re * y.im.re.im)⟩, 0⟩,
    ⟨⟨0, x.re.re.im * y.im.im.re - x.im.im.re * y.re.re.im⟩,
      ⟨-(x.re.re.im * y.im.re.im - x.im.re.im * y.re.re.im), 0⟩⟩⟩

/-- **F — without the floor the demands do not force** (octonion rung): `pertO` meets every
demand, is not the doubling product, and fails the left floor at `x = e₁`, `y = e₄`. -/
theorem the_floor_is_load_bearing_OO :
    Demands oneHH pertO ∧ ¬ (∀ x y : OO, pertO x y = x * y) ∧ ¬ LeftFloor pertO := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y z; unfold pertO
    rw [add_mul]; ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  · intro x y z; unfold pertO
    rw [mul_add]; ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  · intro x; unfold pertO; rw [cd_unit_left oneHH oneHH_mul mul_oneHH]; ext <;> simp [oneHH, oneCC]
  · intro x; unfold pertO; rw [cd_unit_right oneHH mul_oneHH conj_oneHH]; ext <;> simp [oneHH,
      oneCC]
  · intro a c; unfold pertO; rw [cd_old_half]; ext <;> simp
  · intro a; unfold pertO; rw [cd_copy oneHH oneHH_mul]; ext <;> simp [oneHH, oneCC]
  · unfold pertO; rw [cd_half_turn oneHH oneHH_mul conj_oneHH]; ext <;> simp [oneHH, oneCC]
  · intro a; unfold pertO; rw [cd_reverses oneHH oneHH_mul]; ext <;> simp [oneHH, oneCC]
  · intro h; exact absurd (h ⟨⟨⟨0, 1⟩, 0⟩, 0⟩ ⟨0, ⟨⟨0, 1⟩, 0⟩⟩) (by decide)
  · intro h; exact absurd (h ⟨⟨⟨0, 1⟩, 0⟩, 0⟩ ⟨0, ⟨⟨1, 0⟩, 0⟩⟩) (by decide)

/-! ## §7 — the next doubling -/

/-- **F (re-export) — the doubling product on the sedenions `SS = CD OO` is not left
alternative.** -/
theorem the_next_doubling_loses_the_floor :
    ¬ ∀ x y : RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.SS, (x * x) * y = x * (x * y) :=
  RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.the_break_makes_the_sedenions_non_alternative

/-- **F (re-export) — the doubling product on the sedenions has a zero divisor.** -/
theorem the_next_doubling_has_a_zero_divisor :
    ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra

/-! ## §8 — capstone -/

/-- **F (capstone) — the doubling product is forced at the quaternion and octonion rungs.**

(i) On `HH`, a product meets the demands and the left floor exactly when it is the doubling product.
(ii) On `OO`, a product meets the demands and both floors exactly when it is the doubling product.
(iii) The new unit composed with its reversal is the unit,
    and a passage composed with its reversal is
real, at both rungs.
(iv) Dropping the reversal admits the central product,
    which meets every other demand and both floors;
dropping the floor admits a product meeting every demand, at both rungs.
(v) At the sedenions the doubling product is not left alternative and has a zero divisor. -/
theorem the_doubling_product_is_forced :
    (∀ mul : HH → HH → HH, (Demands oneCC mul ∧ LeftFloor mul) ↔ ∀ x y, mul x y = x * y) ∧
    (∀ mul : OO → OO → OO, (Demands oneHH mul ∧ LeftFloor mul ∧ RightFloor mul) ↔
      ∀ x y, mul x y = x * y) ∧
    (ellH * conj ellH = ⟨oneCC, 0⟩ ∧ ellO * conj ellO = ⟨oneHH, 0⟩) ∧
    (∀ x : HH, (x * conj x).im = 0 ∧ (x * conj x).re.im = 0) ∧
    (∀ x : OO, (x * conj x).im = 0 ∧ (x * conj x).re.im = 0 ∧ (x * conj x).re.re.im = 0) ∧
    (¬ (∀ a : HH, centralMul (⟨0, oneHH⟩ : OO) ⟨a, 0⟩ = ⟨0, conj a⟩) ∧
      LeftFloor (centralMul : OO → OO → OO) ∧ RightFloor (centralMul : OO → OO → OO)) ∧
    (Demands oneCC pertH ∧ ¬ LeftFloor pertH) ∧ (Demands oneHH pertO ∧ ¬ LeftFloor pertO) ∧
    (¬ ∀ x y : RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.SS, (x * x) * y = x * (x * y)) ∧
    (∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) := by
  refine ⟨?_, ?_, ⟨ellH_mul_conj, ellO_mul_conj⟩, ?_, ?_, ?_, ?_, ?_,
    the_next_doubling_loses_the_floor, the_next_doubling_has_a_zero_divisor⟩
  · intro mul
    constructor
    · rintro ⟨hd, hl⟩; exact the_product_is_forced_HH mul hd hl
    · intro h
      have : mul = fun x y => x * y := funext fun x => funext fun y => h x y
      subst this; exact cd_meets_HH
  · intro mul
    constructor
    · rintro ⟨hd, hl, hr⟩; exact the_product_is_forced_OO mul hd hl hr
    · intro h
      have : mul = fun x y => x * y := funext fun x => funext fun y => h x y
      subst this; exact cd_meets_OO
  · intro x; rw [mul_conj_HH]; exact ⟨rfl, rfl⟩
  · intro x; rw [mul_conj_OO]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, hl, hr, hrev, -⟩ := the_central_product_drops_only_the_reversal
    exact ⟨hrev, hl, hr⟩
  · obtain ⟨hd, -, hl⟩ := the_floor_is_load_bearing_HH
    exact ⟨hd, hl⟩
  · obtain ⟨hd, -, hl⟩ := the_floor_is_load_bearing_OO
    exact ⟨hd, hl⟩

end RET.Convergence.TheDoublingProductIsForced

#print axioms RET.Convergence.TheDoublingProductIsForced.cd_demands
#print axioms RET.Convergence.TheDoublingProductIsForced.cd_meets_HH
#print axioms RET.Convergence.TheDoublingProductIsForced.cd_meets_OO
#print axioms RET.Convergence.TheDoublingProductIsForced.expand
#print axioms RET.Convergence.TheDoublingProductIsForced.HHTable.table4_forced
#print axioms RET.Convergence.TheDoublingProductIsForced.the_product_is_forced_HH
#print axioms RET.Convergence.TheDoublingProductIsForced.OOTable.table8_forced
#print axioms RET.Convergence.TheDoublingProductIsForced.the_product_is_forced_OO
#print axioms RET.Convergence.TheDoublingProductIsForced.ellH_sq
#print axioms RET.Convergence.TheDoublingProductIsForced.ellO_sq
#print axioms RET.Convergence.TheDoublingProductIsForced.mul_conj_HH
#print axioms RET.Convergence.TheDoublingProductIsForced.mul_conj_OO
#print axioms RET.Convergence.TheDoublingProductIsForced.the_central_product_drops_only_the_reversal
#print axioms RET.Convergence.TheDoublingProductIsForced.the_floor_is_load_bearing_HH
#print axioms RET.Convergence.TheDoublingProductIsForced.the_floor_is_load_bearing_OO
#print axioms RET.Convergence.TheDoublingProductIsForced.the_next_doubling_loses_the_floor
#print axioms RET.Convergence.TheDoublingProductIsForced.the_next_doubling_has_a_zero_divisor
#print axioms RET.Convergence.TheDoublingProductIsForced.the_doubling_product_is_forced
