/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingProductIsForcedByItsNormReading — on `HH = CD CC` and on `OO = CD HH`, a product
  whose passage composed with its reversal lands at the ambient, is a reading, and takes the new
  unit composed with its reversal to the unit, is the doubling product

## §1 — the norm demands

`NormDemands one rc amb mul` says: `mul` is additive in each argument; `⟨one, 0⟩` is a two-sided
unit; the old half multiplies as `A`; the new half is the copy, `⟨a, 0⟩⟨0, one⟩ = ⟨0, a⟩`;
**a passage composed with its reversal lands at the ambient**,
`mul x (conj x) = amb (rc (mul x (conj x)))`; **it is a reading**, the real coordinate of
`(xy)·conj(xy)` is the product of the real coordinates of `x·conj x` and `y·conj y`; **the new unit
composed with its reversal is the unit**, `mul ⟨0, one⟩ (conj ⟨0, one⟩) = ⟨one, 0⟩`. Here `conj`
is the shipped reversal; `rc` is the real coordinate and `amb` the ambient line (`rcH`, `ambH` on
`HH`; `rcO`, `ambO` on `OO`). The reversal-crossing and the floors are not assumed. The half-turn
follows from the lift by additivity alone, since the reversal negates the new unit
(`norm_forces_half_turn_HH`, `norm_forces_half_turn_OO`): the lift and the half-turn are one datum.

## §2 — the reading forces both floors and the reversal

In a `Setting` — coordinates, a product additive in each argument with unit `one`, the reversal
negating every coordinate but the real one, a passage composed with its reversal on the unit line,
its real coordinate a reading and equal to the sum of the squares of the coordinates — the
reading polarizes (`Setting.polar_left`, `Setting.polar_right`, `Setting.four_left`,
`Setting.four_right`), multiplication by `y` is adjoint to multiplication by its reversal
(`Setting.adj_left`, `Setting.adj_right`), and `conj x·(x·y) = N(x)·y`, `(y·x)·conj x = N(x)·y`
(`Setting.left_inv`, `Setting.right_inv`). Hence the left and right floors
(`Setting.left_floor`, `Setting.right_floor`); two imaginary orthogonal elements anticommute
(`Setting.anticomm`), and an imaginary `p` orthogonal to the imaginary part of `x` satisfies
`p·x = conj x·p` (`Setting.crossing_reverses`).

## §3 — the reading pins the sum of squares

`Qf T w` is the real coordinate of `w·conj w` read off a table `T`. If the symmetrized real column
`sgv j · T i j 0 + sgv i · T j i 0` is `2δᵢⱼ`, then `Qf T w = ∑ wₖ²` (`Qf_eq_sumsq`).

## §4 — the quaternion rung

The demands fix the products `eᵢeⱼ` with `i = 0`, `j = 0`, `i, j < 2`, `(i, j) = (1, 2)`, and the
lift fixes `e₂e₂`. Four instances of the reading at `x = eₚ + e_q`, `y = eᵣ + eₛ` whose four
products are among these pin the symmetrized real column (`HHNorm.S_all`), so the norm demands
give the setting of §2 (`setting_HH`). Hence the half-turn and the reversal-crossing
(`norm_forces_half_turn_HH`, `norm_forces_reversal_HH`), the floors, and with
`TheDoublingProductIsForced.the_product_is_forced_HH`,
**`the_product_is_forced_by_its_norm_reading_HH`**.

## §5 — the octonion rung

The same with 21 instances of the reading (`OONorm.S_all`, `setting_OO`,
`norm_forces_half_turn_OO`, `norm_forces_reversal_OO`), and with
`TheDoublingProductIsForced.the_product_is_forced_OO`,
**`the_product_is_forced_by_its_norm_reading_OO`**.

## §6 — the doubling product meets the norm demands

`cd_meets_norm_HH`, `cd_meets_norm_OO` (the reading on `OO` is the shipped
`TheZeroDivisorIsTheBreakCancelling.normOO_mul`).

## §7 — the lift is load-bearing

The **split doubling** `⟨a, b⟩⟨c, d⟩ = ⟨ac + conj(d)·b, d·a + b·conj(c)⟩` is additive, unital,
multiplies the old half as `A`, makes the new half the copy, and a passage composed with its
reversal lands at the ambient and is a reading; the new unit composed with its reversal is the
negative of the unit, and it is not the doubling product
(`the_split_doubling_drops_only_the_lift_HH`, `the_split_doubling_drops_only_the_lift_OO`).

## §8 — convergence with the floor route

On `HH` and on `OO`, the norm demands hold exactly when the demands of `TheDoublingProductIsForced`
and both floors hold (`norm_iff_floor_HH`, `norm_iff_floor_OO`).

## §9 — capstone

`the_doubling_product_is_forced_by_its_norm_reading` assembles §4–§8.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheDoublingProductIsForced

set_option linter.unusedVariables false

namespace RET.Convergence.TheDoublingProductIsForcedByItsNormReading

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero)
open RET.Convergence.TheGluingFloorHoldsForEveryPair
  (cd_re_sub cd_im_sub cd_conj_re cd_conj_im int_conj)
open RET.Convergence.TheDoublingProductIsForced

/-! ## §1 — the norm demands -/

/-- **The norm demands on a product on the doubled carrier `CD A`**, for a unit `one : A`, a
real coordinate `rc : CD A → ℤ` and the ambient line `amb : ℤ → CD A`: `mul` is additive in each
argument; `⟨one, 0⟩` is a two-sided unit; the old half multiplies as `A`; the new half is the copy;
**a passage composed with its reversal lands at the ambient**
(`mul x (conj x) = amb (rc (mul x (conj x)))`); **it is a reading** (the real coordinate of
`(xy)·conj(xy)` is the product of those of `x·conj x` and `y·conj y`); **the new unit composed with
its reversal is the unit**. -/
structure NormDemands {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (one : A)
    (rc : CD A → ℤ) (amb : ℤ → CD A) (mul : CD A → CD A → CD A) : Prop where
  add_left : ∀ x y z, mul (x + y) z = mul x z + mul y z
  add_right : ∀ x y z, mul x (y + z) = mul x y + mul x z
  unit_left : ∀ x, mul ⟨one, 0⟩ x = x
  unit_right : ∀ x, mul x ⟨one, 0⟩ = x
  old_half : ∀ a c : A, mul ⟨a, 0⟩ ⟨c, 0⟩ = ⟨a * c, 0⟩
  copy : ∀ a : A, mul ⟨a, 0⟩ ⟨0, one⟩ = ⟨0, a⟩
  real : ∀ x, mul x (conj x) = amb (rc (mul x (conj x)))
  reading : ∀ x y,
    rc (mul (mul x y) (conj (mul x y))) = rc (mul x (conj x)) * rc (mul y (conj y))
  lift : mul ⟨0, one⟩ (conj ⟨0, one⟩) = ⟨one, 0⟩

/-- The real coordinate on `HH`. -/
def rcH (x : HH) : ℤ := x.re.re

/-- The ambient line in `HH`. -/
def ambH (r : ℤ) : HH := ⟨⟨r, 0⟩, 0⟩

/-- The real coordinate on `OO`. -/
def rcO (x : OO) : ℤ := x.re.re.re

/-- The ambient line in `OO`. -/
def ambO (r : ℤ) : OO := ⟨⟨⟨r, 0⟩, 0⟩, 0⟩

/-! ## §2 — the reading forces both floors and the reversal -/

/-- The sign of the reversal on coordinate `k`: `+1` on the real coordinate, `−1` elsewhere. -/
def sgv {n : ℕ} [NeZero n] (k : Fin n) : ℤ := if k = 0 then 1 else -1

section Concept
variable {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M]

/-- The coordinate inner product. -/
def ip (co : M →+ (Fin n → ℤ)) (x y : M) : ℤ := ∑ k, co x k * co y k

/-- The setting: coordinates `co` with inverse `ofCo`, a product additive in each argument with unit
`one` (coordinates `E 0`), a reversal `cj` negating every coordinate but the real one, such that a
passage composed with its reversal lands on the unit line, its real coordinate is a reading,
    and that
real coordinate is the sum of the squares of the coordinates. -/
structure Setting (co : M →+ (Fin n → ℤ)) (ofCo : (Fin n → ℤ) →+ M) (mul : M → M → M)
    (cj : M → M) (one : M) : Prop where
  hof : ∀ x, ofCo (co x) = x
  hco : ∀ v, co (ofCo v) = v
  add_left : ∀ x y z, mul (x + y) z = mul x z + mul y z
  add_right : ∀ x y z, mul x (y + z) = mul x y + mul x z
  one_co : co one = E 0
  unit_left : ∀ x, mul one x = x
  unit_right : ∀ x, mul x one = x
  cj_co : ∀ x, co (cj x) = fun k => sgv k * co x k
  real : ∀ x k, k ≠ 0 → co (mul x (cj x)) k = 0
  read : ∀ x y, co (mul (mul x y) (cj (mul x y))) 0 = co (mul x (cj x)) 0 * co (mul y (cj y)) 0
  euclid : ∀ x, co (mul x (cj x)) 0 = ∑ k, co x k ^ 2

variable {co : M →+ (Fin n → ℤ)} {ofCo : (Fin n → ℤ) →+ M} {mul : M → M → M} {cj : M → M}
  {one : M}

namespace Setting

theorem ext' (s : Setting co ofCo mul cj one) {x y : M} (h : co x = co y) : x = y := by
  rw [← s.hof x, h, s.hof]

/-- left multiplication as an additive map -/
def lmul (s : Setting co ofCo mul cj one) (x : M) : M →+ M :=
  AddMonoidHom.mk' (mul x) (s.add_right x)

/-- right multiplication as an additive map -/
def rmul (s : Setting co ofCo mul cj one) (y : M) : M →+ M :=
  AddMonoidHom.mk' (fun x => mul x y) (fun a b => s.add_left a b y)

theorem mul_smul_left (s : Setting co ofCo mul cj one) (c : ℤ) (x y : M) :
    mul (c • x) y = c • mul x y := map_zsmul (s.rmul y) c x

theorem mul_smul_right (s : Setting co ofCo mul cj one) (c : ℤ) (x y : M) :
    mul x (c • y) = c • mul x y := map_zsmul (s.lmul x) c y

theorem mul_sub_left (s : Setting co ofCo mul cj one) (x y z : M) :
    mul (x - y) z = mul x z - mul y z := map_sub (s.rmul z) x y

theorem mul_sub_right (s : Setting co ofCo mul cj one) (x y z : M) :
    mul x (y - z) = mul x y - mul x z := map_sub (s.lmul x) y z

theorem mul_neg_left (s : Setting co ofCo mul cj one) (x y : M) : mul (-x) y = -mul x y :=
  map_neg (s.rmul y) x

theorem mul_neg_right (s : Setting co ofCo mul cj one) (x y : M) : mul x (-y) = -mul x y :=
  map_neg (s.lmul x) y

/-- the reversal is `2·re(x)·1 − x` -/
theorem cj_eq (s : Setting co ofCo mul cj one) (x : M) : cj x = (2 * co x 0) • one - x := by
  apply s.ext'
  funext k
  rw [s.cj_co, map_sub, map_zsmul, s.one_co]
  by_cases hk : k = 0
  · subst hk; simp [sgv, E]; ring
  · simp [sgv, E, hk]

theorem cj_cj (s : Setting co ofCo mul cj one) (x : M) : cj (cj x) = x := by
  apply s.ext'
  funext k
  rw [s.cj_co, s.cj_co]
  by_cases hk : k = 0 <;> simp [sgv, hk]

omit [NeZero n] in
theorem ip_comm (x y : M) : ip co x y = ip co y x := by
  unfold ip; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

omit [NeZero n] in
theorem ip_add_left (x y z : M) : ip co (x + y) z = ip co x z + ip co y z := by
  simp only [ip, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [NeZero n] in
theorem ip_add_right (x y z : M) : ip co x (y + z) = ip co x y + ip co x z := by
  simp only [ip, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [NeZero n] in
theorem ip_sub_right (x y z : M) : ip co x (y - z) = ip co x y - ip co x z := by
  simp only [ip, map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [NeZero n] in
theorem ip_smul_left (c : ℤ) (x y : M) : ip co (c • x) y = c * ip co x y := by
  simp only [ip, map_zsmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [NeZero n] in
theorem ip_smul_right (c : ℤ) (x y : M) : ip co x (c • y) = c * ip co x y := by
  simp only [ip, map_zsmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem ip_one (s : Setting co ofCo mul cj one) (x : M) : ip co x one = co x 0 := by
  simp [ip, s.one_co, E, Pi.single_apply]

theorem ip_basis (s : Setting co ofCo mul cj one) (x : M) (k : Fin n) :
    ip co x (ofCo (E k)) = co x k := by
  simp [ip, s.hco, E, Pi.single_apply]

/-- the norm: the real coordinate of a passage composed with its reversal -/
def nm (co : M →+ (Fin n → ℤ)) (mul : M → M → M) (cj : M → M) (x : M) : ℤ := co (mul x (cj x)) 0

theorem nm_eq (s : Setting co ofCo mul cj one) (x : M) : nm co mul cj x = ip co x x := by
  rw [nm, s.euclid]; simp only [ip, sq]

theorem nm_add (s : Setting co ofCo mul cj one) (x y : M) :
    nm co mul cj (x + y) = nm co mul cj x + nm co mul cj y + 2 * ip co x y := by
  rw [s.nm_eq, s.nm_eq, s.nm_eq, ip_add_left, ip_add_right, ip_add_right, ip_comm y x]; ring

theorem read' (s : Setting co ofCo mul cj one) (x y : M) :
    nm co mul cj (mul x y) = nm co mul cj x * nm co mul cj y := s.read x y

/-- the reversal composed with a passage lands on the unit -/
theorem mul_cj_self (s : Setting co ofCo mul cj one) (x : M) :
    mul x (cj x) = nm co mul cj x • one := by
  apply s.ext'
  funext k
  rw [map_zsmul, s.one_co]
  by_cases hk : k = 0
  · subst hk; simp [nm, E]
  · rw [s.real x k hk]; simp [E, hk]

theorem polar_left (s : Setting co ofCo mul cj one) (x y z : M) :
    ip co (mul x y) (mul x z) = nm co mul cj x * ip co y z := by
  have h := s.read' x (y + z)
  rw [s.add_right, s.nm_add, s.nm_add, s.read', s.read'] at h
  have : 2 * ip co (mul x y) (mul x z) = 2 * (nm co mul cj x * ip co y z) := by linear_combination h
  omega

theorem polar_right (s : Setting co ofCo mul cj one) (x y z : M) :
    ip co (mul y x) (mul z x) = nm co mul cj x * ip co y z := by
  have h := s.read' (y + z) x
  rw [s.add_left, s.nm_add, s.nm_add, s.read', s.read'] at h
  have : 2 * ip co (mul y x) (mul z x) = 2 * (nm co mul cj x * ip co y z) := by linear_combination h
  omega

theorem four_left (s : Setting co ofCo mul cj one) (x w y z : M) :
    ip co (mul x y) (mul w z) + ip co (mul w y) (mul x z) = 2 * ip co x w * ip co y z := by
  have h := s.polar_left (x + w) y z
  rw [s.add_left, s.add_left, ip_add_left, ip_add_right, ip_add_right, s.nm_add,
    s.polar_left, s.polar_left] at h
  linear_combination h

theorem four_right (s : Setting co ofCo mul cj one) (x w y z : M) :
    ip co (mul y x) (mul z w) + ip co (mul y w) (mul z x) = 2 * ip co x w * ip co y z := by
  have h := s.polar_right (x + w) y z
  rw [s.add_right, s.add_right, ip_add_left, ip_add_right, ip_add_right, s.nm_add,
    s.polar_right, s.polar_right] at h
  linear_combination h

/-- right multiplication by `y` is adjoint to right multiplication by its reversal -/
theorem adj_right (s : Setting co ofCo mul cj one) (x y w : M) :
    ip co (mul x y) w = ip co x (mul w (cj y)) := by
  have h := s.four_left x w y one
  rw [s.unit_right, s.unit_right, s.ip_one] at h
  rw [s.cj_eq y, s.mul_sub_right, s.mul_smul_right, s.unit_right, ip_sub_right, ip_smul_right,
    ip_comm x (mul w y)]
  linear_combination h

/-- left multiplication by `y` is adjoint to left multiplication by its reversal -/
theorem adj_left (s : Setting co ofCo mul cj one) (x y w : M) :
    ip co (mul y x) w = ip co x (mul (cj y) w) := by
  have h := s.four_right x w y one
  rw [s.unit_left, s.unit_left, s.ip_one] at h
  rw [s.cj_eq y, s.mul_sub_left, s.mul_smul_left, s.unit_left, ip_sub_right, ip_smul_right,
    ip_comm x (mul y w)]
  linear_combination h

theorem ext_ip (s : Setting co ofCo mul cj one) {x y : M} (h : ∀ z, ip co x z = ip co y z) :
    x = y := by
  apply s.ext'
  funext k
  rw [← s.ip_basis x k, ← s.ip_basis y k, h]

theorem left_inv (s : Setting co ofCo mul cj one) (x y : M) :
    mul (cj x) (mul x y) = nm co mul cj x • y := by
  apply s.ext_ip
  intro z
  rw [s.adj_left, s.cj_cj, s.polar_left, ip_smul_left]

theorem right_inv (s : Setting co ofCo mul cj one) (x y : M) :
    mul (mul y x) (cj x) = nm co mul cj x • y := by
  apply s.ext_ip
  intro z
  rw [s.adj_right, s.cj_cj, s.polar_right, ip_smul_left]

theorem sq_eq (s : Setting co ofCo mul cj one) (x : M) :
    mul x x = (2 * co x 0) • x - nm co mul cj x • one := by
  have h := s.mul_cj_self x
  rw [s.cj_eq x, s.mul_sub_right, s.mul_smul_right, s.unit_right] at h
  rw [← h]; abel

/-- **F — the left floor.** -/
theorem left_floor (s : Setting co ofCo mul cj one) : LeftFloor mul := by
  intro x y
  have h := s.left_inv x y
  rw [s.cj_eq x, s.mul_sub_left, s.mul_smul_left, s.unit_left] at h
  rw [s.sq_eq x, s.mul_sub_left, s.mul_smul_left, s.mul_smul_left, s.unit_left, ← h]
  abel

/-- **F — the right floor.** -/
theorem right_floor (s : Setting co ofCo mul cj one) : RightFloor mul := by
  intro x y
  have h := s.right_inv x y
  rw [s.cj_eq x, s.mul_sub_right, s.mul_smul_right, s.unit_right] at h
  rw [s.sq_eq x, s.mul_sub_right, s.mul_smul_right, s.mul_smul_right, s.unit_right, ← h]
  abel

/-- **F — two imaginary, orthogonal elements anticommute.** -/
theorem anticomm (s : Setting co ofCo mul cj one) (p q : M) (hp : co p 0 = 0) (hq : co q 0 = 0)
    (hpq : ip co p q = 0) : mul p q = -mul q p := by
  have hcp : cj p = -p := by rw [s.cj_eq, hp]; simp
  have hcq : cj q = -q := by rw [s.cj_eq, hq]; simp
  have hcpq : cj (p + q) = -(p + q) := by rw [s.cj_eq, map_add, Pi.add_apply, hp, hq]; simp
  have h := s.mul_cj_self (p + q)
  have h1 := s.mul_cj_self p
  have h2 := s.mul_cj_self q
  rw [s.nm_add, hpq, hcpq, s.mul_neg_right, s.add_left, s.add_right, s.add_right] at h
  rw [hcp, s.mul_neg_right] at h1
  rw [hcq, s.mul_neg_right] at h2
  rw [mul_zero, add_zero, add_smul, ← h1, ← h2] at h
  have : mul p q + mul q p = 0 := by
    calc mul p q + mul q p
        = -(-(mul p p + mul p q + (mul q p + mul q q))) - mul p p - mul q q := by abel
      _ = -(-mul p p + -mul q q) - mul p p - mul q q := by rw [h]
      _ = 0 := by abel
  exact eq_neg_of_add_eq_zero_left this

/-- **F — crossing an imaginary element orthogonal to the imaginary part of `x` reverses `x`.** -/
theorem crossing_reverses (s : Setting co ofCo mul cj one) (p x : M) (hp : co p 0 = 0)
    (hpx : ip co p (x - co x 0 • one) = 0) : mul p x = mul (cj x) p := by
  have hcj := s.cj_eq x
  set c := co x 0 with hc
  set q := x - c • one with hqdef
  have hq : co q 0 = 0 := by
    rw [hqdef, map_sub, map_zsmul, s.one_co]; simp [E, hc]
  have hx : x = q + c • one := by rw [hqdef]; abel
  have hcj' : cj x = c • one - q := by rw [hcj, hqdef, two_mul, add_smul]; abel
  have ha := s.anticomm p q hp hq hpx
  calc mul p x = mul p q + c • mul p one := by
        conv_lhs => rw [hx]
        rw [s.add_right, s.mul_smul_right]
    _ = c • p - mul q p := by rw [ha, s.unit_right]; abel
    _ = mul (cj x) p := by rw [hcj', s.mul_sub_left (c • one) q p, s.mul_smul_left c one p,
        s.unit_left]

end Setting

end Concept

/-! ## §3 — the reading pins the sum of squares -/

section Quad
variable {n : ℕ} [NeZero n] (T : Fin n → Fin n → Fin n → ℤ)

/-- The real coordinate of `w·conj w` read off a table `T`. -/
def Qf (w : Fin n → ℤ) : ℤ := ∑ i, ∑ j, w i * (sgv j * w j) * T i j 0

/-- Its polarization. -/
def Bf (x y : Fin n → ℤ) : ℤ := ∑ i, ∑ j, (x i * (sgv j * y j) + y i * (sgv j * x j)) * T i j 0

theorem Qf_add (x y : Fin n → ℤ) : Qf T (x + y) = Qf T x + Qf T y + Bf T x y := by
  simp only [Qf, Bf, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qf_neg (x : Fin n → ℤ) : Qf T (-x) = Qf T x := by
  simp only [Qf, Pi.neg_apply]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Bf_add_left (x x' y : Fin n → ℤ) : Bf T (x + x') y = Bf T x y + Bf T x' y := by
  simp only [Bf, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Bf_add_right (x y y' : Fin n → ℤ) : Bf T x (y + y') = Bf T x y + Bf T x y' := by
  simp only [Bf, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Bf_neg_left (x y : Fin n → ℤ) : Bf T (-x) y = -Bf T x y := by
  simp only [Bf, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Bf_neg_right (x y : Fin n → ℤ) : Bf T x (-y) = -Bf T x y := by
  simp only [Bf, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qf_E (s : Fin n) : Qf T (E s) = sgv s * T s s 0 := by
  unfold Qf
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [E, hb]) (by simp)]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [E, hb]) (by simp)]
  simp [E]

theorem Bf_E_E (s t : Fin n) : Bf T (E s) (E t) = sgv t * T s t 0 + sgv s * T t s 0 := by
  simp only [Bf, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single s (fun b _ hb => by simp [E, hb]) (by simp)]
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [E, hb]) (by simp)]
    simp [E]
  · rw [Finset.sum_eq_single t (fun b _ hb => by simp [E, hb]) (by simp)]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [E, hb]) (by simp)]
    simp [E]

theorem Qf_tm (u : Fin n → ℤ) : tm T u (fun k => sgv k * u k) 0 = Qf T u := by
  simp only [tm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Qf]

/-- **F — the symmetrized real column pins the sum of squares.** If
`sgv j · T i j 0 + sgv i · T j i 0` is `2` on the diagonal and `0` off it, then `Qf T w = ∑ wₖ²`. -/
theorem Qf_eq_sumsq (hS : ∀ i j, sgv j * T i j 0 + sgv i * T j i 0 = if i = j then 2 else 0)
    (w : Fin n → ℤ) : Qf T w = ∑ k, w k ^ 2 := by
  have h2 : 2 * Qf T w = ∑ i, ∑ j, w i * w j * (sgv j * T i j 0 + sgv i * T j i 0) := by
    have hsw : Qf T w = ∑ i, ∑ j, w j * (sgv i * w i) * T j i 0 := by
      unfold Qf; exact Finset.sum_comm
    calc 2 * Qf T w = Qf T w + Qf T w := two_mul _
      _ = ∑ i, ∑ j, w i * (sgv j * w j) * T i j 0 + ∑ i, ∑ j, w j * (sgv i * w i) * T j i 0 := by
          rw [← hsw]; rfl
      _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [hS, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  have : 2 * Qf T w = 2 * ∑ k, w k ^ 2 := by
    rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  omega

end Quad

/-! ## §4 — the quaternion rung -/

namespace HHNorm

/-- What the norm demands say about a table on `Fin 4`. -/
structure NTable4 (T : Fin 4 → Fin 4 → Fin 4 → ℤ) : Prop where
  read : ∀ u v, Qf T (tm T u v) = Qf T u * Qf T v
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 4, i.val < 2 → j.val < 2 → T i j = cdT4 i j
  copy : ∀ i : Fin 4, i.val < 2 → T i 2 = cdT4 i 2
  lift : T 2 2 = cdT4 2 2

variable {T : Fin 4 → Fin 4 → Fin 4 → ℤ}

theorem p_1_1 (h : NTable4 T) : T 1 1 = -E 0 :=
  (h.old 1 1 (by decide) (by decide)).trans (by decide)

theorem p_1_2 (h : NTable4 T) : T 1 2 = E 3 :=
  (h.copy 1 (by decide)).trans (by decide)

theorem p_2_2 (h : NTable4 T) : T 2 2 = -E 0 :=
  h.lift.trans (by decide)

theorem ri_0_1_0_2 (h : NTable4 T) : -1 - T 1 3 0 - T 2 1 0 - T 2 3 0 - T 3 1 0 - T 3 2 0 -
    T 3 3 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 0 + E 2)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_2_2 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_1_2 (h : NTable4 T) : -1 - T 1 3 0 + T 2 1 0 - T 2 3 0 - T 3 1 0 - T 3 2 0 -
    T 3 3 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 1 + E 2)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_2_2 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_2_2 (h : NTable4 T) : -4 - 4 * T 2 3 0 - 4 * T 3 2 0 - 4 * T 3 3 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 2 + E 2)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_2_2 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_1_0_2 (h : NTable4 T) : -4 - 4 * T 1 3 0 - 4 * T 3 1 0 - 4 * T 3 3 0 = 0 := by
  have H := h.read (E 1 + E 1) (E 0 + E 2)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_2_2 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem S_0_0 (h : NTable4 T) :
    sgv (0 : Fin 4) * T 0 0 0 + sgv (0 : Fin 4) * T 0 0 0 =
      if (0 : Fin 4) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, E, Pi.single_apply, Fin.isValue, ↓reduceIte]
  all_goals norm_num

theorem S_0_1 (h : NTable4 T) :
    sgv (1 : Fin 4) * T 0 1 0 + sgv (0 : Fin 4) * T 1 0 0 =
      if (0 : Fin 4) = 1 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_2 (h : NTable4 T) :
    sgv (2 : Fin 4) * T 0 2 0 + sgv (0 : Fin 4) * T 2 0 0 =
      if (0 : Fin 4) = 2 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_3 (h : NTable4 T) :
    sgv (3 : Fin 4) * T 0 3 0 + sgv (0 : Fin 4) * T 3 0 0 =
      if (0 : Fin 4) = 3 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_0 (h : NTable4 T) :
    sgv (0 : Fin 4) * T 1 0 0 + sgv (1 : Fin 4) * T 0 1 0 =
      if (1 : Fin 4) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_1 (h : NTable4 T) :
    sgv (1 : Fin 4) * T 1 1 0 + sgv (1 : Fin 4) * T 1 1 0 =
      if (1 : Fin 4) = 1 then 2 else 0 := by
  simp only [sgv, p_1_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_2 (h : NTable4 T) :
    sgv (2 : Fin 4) * T 1 2 0 + sgv (1 : Fin 4) * T 2 1 0 =
      if (1 : Fin 4) = 2 then 2 else 0 := by
  simp only [sgv, p_1_2 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  omega

theorem S_1_3 (h : NTable4 T) :
    sgv (3 : Fin 4) * T 1 3 0 + sgv (1 : Fin 4) * T 3 1 0 =
      if (1 : Fin 4) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  have I_0_1_2_2 := ri_0_1_2_2 h
  omega

theorem S_2_0 (h : NTable4 T) :
    sgv (0 : Fin 4) * T 2 0 0 + sgv (2 : Fin 4) * T 0 2 0 =
      if (2 : Fin 4) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_1 (h : NTable4 T) :
    sgv (1 : Fin 4) * T 2 1 0 + sgv (2 : Fin 4) * T 1 2 0 =
      if (2 : Fin 4) = 1 then 2 else 0 := by
  simp only [sgv, p_1_2 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  omega

theorem S_2_2 (h : NTable4 T) :
    sgv (2 : Fin 4) * T 2 2 0 + sgv (2 : Fin 4) * T 2 2 0 =
      if (2 : Fin 4) = 2 then 2 else 0 := by
  simp only [sgv, p_2_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_3 (h : NTable4 T) :
    sgv (3 : Fin 4) * T 2 3 0 + sgv (2 : Fin 4) * T 3 2 0 =
      if (2 : Fin 4) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  have I_1_1_0_2 := ri_1_1_0_2 h
  omega

theorem S_3_0 (h : NTable4 T) :
    sgv (0 : Fin 4) * T 3 0 0 + sgv (3 : Fin 4) * T 0 3 0 =
      if (3 : Fin 4) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_3_1 (h : NTable4 T) :
    sgv (1 : Fin 4) * T 3 1 0 + sgv (3 : Fin 4) * T 1 3 0 =
      if (3 : Fin 4) = 1 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  have I_0_1_2_2 := ri_0_1_2_2 h
  omega

theorem S_3_2 (h : NTable4 T) :
    sgv (2 : Fin 4) * T 3 2 0 + sgv (3 : Fin 4) * T 2 3 0 =
      if (3 : Fin 4) = 2 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  have I_1_1_0_2 := ri_1_1_0_2 h
  omega

theorem S_3_3 (h : NTable4 T) :
    sgv (3 : Fin 4) * T 3 3 0 + sgv (3 : Fin 4) * T 3 3 0 =
      if (3 : Fin 4) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_2 := ri_0_1_0_2 h
  have I_0_1_1_2 := ri_0_1_1_2 h
  have I_0_1_2_2 := ri_0_1_2_2 h
  have I_1_1_0_2 := ri_1_1_0_2 h
  omega

theorem S_all (h : NTable4 T) (i j : Fin 4) :
    sgv j * T i j 0 + sgv i * T j i 0 = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j
  exacts [S_0_0 h,
    S_0_1 h,
    S_0_2 h,
    S_0_3 h,
    S_1_0 h,
    S_1_1 h,
    S_1_2 h,
    S_1_3 h,
    S_2_0 h,
    S_2_1 h,
    S_2_2 h,
    S_2_3 h,
    S_3_0 h,
    S_3_1 h,
    S_3_2 h,
    S_3_3 h]

end HHNorm

theorem coH_conj (x : HH) : coH (conj x) = fun k => sgv k * coH x k := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
  funext k
  fin_cases k <;> simp [coH, sgv, cd_conj_re, cd_conj_im, int_conj]

theorem conj_ell_HH : conj (⟨0, oneCC⟩ : HH) = -⟨0, oneCC⟩ := by decide

/-- **F — the new unit squares to the half-turn**, from the norm demands (quaternion rung). -/
theorem norm_forces_half_turn_HH {mul : HH → HH → HH} (h : NormDemands oneCC rcH ambH mul) :
    mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩ := by
  have hl := h.lift
  have hn : mul ⟨0, oneCC⟩ (-⟨0, oneCC⟩) = -mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ :=
    map_neg (AddMonoidHom.mk' (mul ⟨0, oneCC⟩) (h.add_right ⟨0, oneCC⟩)) _
  rw [conj_ell_HH, hn] at hl
  have : mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = -⟨oneCC, 0⟩ := by rw [← hl]; simp
  rw [this]; decide

theorem ntable_of_HH {mul : HH → HH → HH} (h : NormDemands oneCC rcH ambH mul) :
    HHNorm.NTable4 (tableOf4 mul) := by
  have key : ∀ u v, tm (tableOf4 mul) u v = coH (mul (ofCoH u) (ofCoH v)) := by
    intro u v
    rw [expand coH ofCoH ofCoH_coH mul h.add_left h.add_right, coH_ofCoH, coH_ofCoH]
    rfl
  have hq : ∀ x, Qf (tableOf4 mul) (coH x) = rcH (mul x (conj x)) := by
    intro x
    have e := expand coH ofCoH ofCoH_coH mul h.add_left h.add_right x (conj x)
    have hr : rcH (mul x (conj x)) = coH (mul x (conj x)) 0 := rfl
    rw [hr, e, coH_conj, Qf_tm]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hr := h.reading (ofCoH u) (ofCoH v)
    rw [← hq, ← hq, ← hq, coH_ofCoH, coH_ofCoH, ← key] at hr
    exact hr
  · intro j
    show coH (mul (ofCoH (E 0)) (ofCoH (E j))) = E j
    rw [eH_zero, h.unit_left, coH_ofCoH]
  · intro i
    show coH (mul (ofCoH (E i)) (ofCoH (E 0))) = E i
    rw [eH_zero, h.unit_right, coH_ofCoH]
  · intro i j hi hj
    show coH (mul (ofCoH (E i)) (ofCoH (E j))) = coH (ofCoH (E i) * ofCoH (E j))
    rw [eH_lo i hi, eH_lo j hj, h.old_half, cd_old_half]
  · intro i hi
    show coH (mul (ofCoH (E i)) (ofCoH (E 2))) = coH (ofCoH (E i) * ofCoH (E 2))
    rw [eH_lo i hi, eH_two, h.copy, cd_copy oneCC oneCC_mul]
  · show coH (mul (ofCoH (E 2)) (ofCoH (E 2))) = coH (ofCoH (E 2) * ofCoH (E 2))
    rw [eH_two, norm_forces_half_turn_HH h, cd_half_turn oneCC oneCC_mul conj_oneCC]

/-- **F — the norm demands give the setting of §2** (quaternion rung): the real coordinate of a
passage composed with its reversal is the sum of the squares of its coordinates. -/
theorem setting_HH {mul : HH → HH → HH} (h : NormDemands oneCC rcH ambH mul) :
    Setting coH ofCoH mul conj (⟨oneCC, 0⟩ : HH) := by
  have hT := ntable_of_HH h
  have hq : ∀ x, Qf (tableOf4 mul) (coH x) = rcH (mul x (conj x)) := by
    intro x
    have e := expand coH ofCoH ofCoH_coH mul h.add_left h.add_right x (conj x)
    have hr : rcH (mul x (conj x)) = coH (mul x (conj x)) 0 := rfl
    rw [hr, e, coH_conj, Qf_tm]
    rfl
  refine ⟨ofCoH_coH, coH_ofCoH, h.add_left, h.add_right, by decide, h.unit_left, h.unit_right,
      coH_conj,
    ?_, fun x y => h.reading x y, ?_⟩
  · intro x k hk
    rw [h.real x]
    generalize rcH (mul x (conj x)) = r
    fin_cases k
    · exact absurd rfl hk
    all_goals rfl
  · intro x
    show rcH (mul x (conj x)) = _
    rw [← hq, Qf_eq_sumsq _ (HHNorm.S_all hT)]

/-- **F — crossing the new unit reverses what crosses**, from the norm demands (quaternion rung). -/
theorem norm_forces_reversal_HH {mul : HH → HH → HH} (h : NormDemands oneCC rcH ambH mul) (a : CC) :
    mul ⟨0, oneCC⟩ ⟨a, 0⟩ = ⟨0, conj a⟩ := by
  have s := setting_HH h
  have hE : coH (⟨0, oneCC⟩ : HH) = E 2 := by decide
  have hpx : ip coH (⟨0, oneCC⟩ : HH) (⟨a, 0⟩ - coH ⟨a, 0⟩ 0 • (⟨oneCC, 0⟩ : HH)) = 0 := by
    simp only [ip, hE, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [coH]
  rw [s.crossing_reverses _ _ (by rw [hE]; decide) hpx]
  have hc : conj (⟨a, 0⟩ : HH) = ⟨conj a, 0⟩ := by ext <;> simp [cd_conj_re, cd_conj_im]
  rw [hc, h.copy]

/-- **F — THE PRODUCT IS FORCED BY ITS NORM READING** (quaternion rung). A product on `HH`
meeting the norm demands — additive, unital, the old half multiplying as `CC`,
    the new half the copy,
a passage composed with its reversal landing at the ambient, the real coordinate of that passage a
reading, and the new unit composed with its reversal the unit — is the doubling product. -/
theorem the_product_is_forced_by_its_norm_reading_HH (mul : HH → HH → HH)
    (h : NormDemands oneCC rcH ambH mul) : ∀ x y, mul x y = x * y :=
  the_product_is_forced_HH mul ⟨h.add_left, h.add_right, h.unit_left, h.unit_right, h.old_half,
      h.copy,
    norm_forces_half_turn_HH h, norm_forces_reversal_HH h⟩ (setting_HH h).left_floor

/-! ## §5 — the octonion rung -/

namespace OONorm

/-- What the norm demands say about a table on `Fin 8`. -/
structure NTable8 (T : Fin 8 → Fin 8 → Fin 8 → ℤ) : Prop where
  read : ∀ u v, Qf T (tm T u v) = Qf T u * Qf T v
  row0 : ∀ j, T 0 j = E j
  col0 : ∀ i, T i 0 = E i
  old : ∀ i j : Fin 8, i.val < 4 → j.val < 4 → T i j = cdT8 i j
  copy : ∀ i : Fin 8, i.val < 4 → T i 4 = cdT8 i 4
  lift : T 4 4 = cdT8 4 4

variable {T : Fin 8 → Fin 8 → Fin 8 → ℤ}

theorem p_1_1 (h : NTable8 T) : T 1 1 = -E 0 :=
  (h.old 1 1 (by decide) (by decide)).trans (by decide)

theorem p_1_2 (h : NTable8 T) : T 1 2 = E 3 :=
  (h.old 1 2 (by decide) (by decide)).trans (by decide)

theorem p_1_3 (h : NTable8 T) : T 1 3 = -E 2 :=
  (h.old 1 3 (by decide) (by decide)).trans (by decide)

theorem p_1_4 (h : NTable8 T) : T 1 4 = E 5 :=
  (h.copy 1 (by decide)).trans (by decide)

theorem p_2_1 (h : NTable8 T) : T 2 1 = -E 3 :=
  (h.old 2 1 (by decide) (by decide)).trans (by decide)

theorem p_2_2 (h : NTable8 T) : T 2 2 = -E 0 :=
  (h.old 2 2 (by decide) (by decide)).trans (by decide)

theorem p_2_3 (h : NTable8 T) : T 2 3 = E 1 :=
  (h.old 2 3 (by decide) (by decide)).trans (by decide)

theorem p_2_4 (h : NTable8 T) : T 2 4 = E 6 :=
  (h.copy 2 (by decide)).trans (by decide)

theorem p_3_1 (h : NTable8 T) : T 3 1 = E 2 :=
  (h.old 3 1 (by decide) (by decide)).trans (by decide)

theorem p_3_2 (h : NTable8 T) : T 3 2 = -E 1 :=
  (h.old 3 2 (by decide) (by decide)).trans (by decide)

theorem p_3_3 (h : NTable8 T) : T 3 3 = -E 0 :=
  (h.old 3 3 (by decide) (by decide)).trans (by decide)

theorem p_3_4 (h : NTable8 T) : T 3 4 = E 7 :=
  (h.copy 3 (by decide)).trans (by decide)

theorem p_4_4 (h : NTable8 T) : T 4 4 = -E 0 :=
  h.lift.trans (by decide)

theorem ri_0_1_0_4 (h : NTable8 T) : -1 - T 1 5 0 - T 4 1 0 - T 4 5 0 - T 5 1 0 - T 5 4 0 -
    T 5 5 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_1_4 (h : NTable8 T) : -1 - T 1 5 0 + T 4 1 0 - T 4 5 0 - T 5 1 0 - T 5 4 0 -
    T 5 5 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 1 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_4 h, p_4_4 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_2_4 (h : NTable8 T) : -1 - T 2 5 0 - T 3 5 0 + T 4 2 0 - T 4 3 0 - T 4 5 0 -
    T 5 2 0 - T 5 3 0 - T 5 4 0 - T 5 5 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 2 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_1_4 h,
      p_2_2 h, p_2_3 h, p_2_4 h, p_3_2 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_3_4 (h : NTable8 T) : -1 + T 2 5 0 - T 3 5 0 + T 4 2 0 + T 4 3 0 - T 4 5 0 +
    T 5 2 0 - T 5 3 0 - T 5 4 0 - T 5 5 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 3 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_3 h, p_1_4 h,
      p_2_2 h, p_2_3 h, p_2_4 h, p_3_2 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_1_4_4 (h : NTable8 T) : -4 - 4 * T 4 5 0 - 4 * T 5 4 0 - 4 * T 5 5 0 = 0 := by
  have H := h.read (E 0 + E 1) (E 4 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_0_4 (h : NTable8 T) : -1 - T 2 6 0 - T 4 2 0 - T 4 6 0 - T 6 2 0 - T 6 4 0 -
    T 6 6 0 = 0 := by
  have H := h.read (E 0 + E 2) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_1_4 (h : NTable8 T) : -1 - T 1 6 0 + T 3 6 0 + T 4 1 0 + T 4 3 0 - T 4 6 0 -
    T 6 1 0 + T 6 3 0 - T 6 4 0 - T 6 6 0 = 0 := by
  have H := h.read (E 0 + E 2) (E 1 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_3 h, p_1_4 h,
      p_2_1 h, p_2_2 h, p_2_4 h, p_3_1 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_2_4 (h : NTable8 T) : -1 - T 2 6 0 + T 4 2 0 - T 4 6 0 - T 6 2 0 - T 6 4 0 -
    T 6 6 0 = 0 := by
  have H := h.read (E 0 + E 2) (E 2 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_4 h, p_4_4 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_3_4 (h : NTable8 T) : -1 - T 1 6 0 - T 3 6 0 - T 4 1 0 + T 4 3 0 - T 4 6 0 -
    T 6 1 0 - T 6 3 0 - T 6 4 0 - T 6 6 0 = 0 := by
  have H := h.read (E 0 + E 2) (E 3 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_3 h, p_1_4 h,
      p_2_2 h, p_2_3 h, p_2_4 h, p_3_1 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_2_4_4 (h : NTable8 T) : -4 - 4 * T 4 6 0 - 4 * T 6 4 0 - 4 * T 6 6 0 = 0 := by
  have H := h.read (E 0 + E 2) (E 4 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_0_4 (h : NTable8 T) : -1 - T 3 7 0 - T 4 3 0 - T 4 7 0 - T 7 3 0 - T 7 4 0 -
    T 7 7 0 = 0 := by
  have H := h.read (E 0 + E 3) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_1_4 (h : NTable8 T) : -1 - T 1 7 0 - T 2 7 0 + T 4 1 0 - T 4 2 0 - T 4 7 0 -
    T 7 1 0 - T 7 2 0 - T 7 4 0 - T 7 7 0 = 0 := by
  have H := h.read (E 0 + E 3) (E 1 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_1_4 h,
      p_2_1 h, p_2_2 h, p_2_4 h, p_3_1 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_2_4 (h : NTable8 T) : -1 + T 1 7 0 - T 2 7 0 + T 4 1 0 + T 4 2 0 - T 4 7 0 +
    T 7 1 0 - T 7 2 0 - T 7 4 0 - T 7 7 0 = 0 := by
  have H := h.read (E 0 + E 3) (E 2 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_1_4 h,
      p_2_1 h, p_2_2 h, p_2_4 h, p_3_2 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_3_4 (h : NTable8 T) : -1 - T 3 7 0 + T 4 3 0 - T 4 7 0 - T 7 3 0 - T 7 4 0 -
    T 7 7 0 = 0 := by
  have H := h.read (E 0 + E 3) (E 3 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add,
      Qf_neg, Qf_E,
    Bf_add_left, Bf_add_right, Bf_neg_left, Bf_neg_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_0_3_4_4 (h : NTable8 T) : -4 - 4 * T 4 7 0 - 4 * T 7 4 0 - 4 * T 7 7 0 = 0 := by
  have H := h.read (E 0 + E 3) (E 4 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_1_0_4 (h : NTable8 T) : -4 - 4 * T 1 5 0 - 4 * T 5 1 0 - 4 * T 5 5 0 = 0 := by
  have H := h.read (E 1 + E 1) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_2_0_4 (h : NTable8 T) : -2 - T 1 5 0 - T 1 6 0 - T 2 5 0 - T 2 6 0 - T 5 1 0 -
    T 5 2 0 - T 5 5 0 - T 5 6 0 - T 6 1 0 - T 6 2 0 - T 6 5 0 - T 6 6 0 = 0 := by
  have H := h.read (E 1 + E 2) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_2 h, p_1_4 h,
      p_2_1 h, p_2_2 h, p_2_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_1_3_0_4 (h : NTable8 T) : -2 - T 1 5 0 - T 1 7 0 - T 3 5 0 - T 3 7 0 - T 5 1 0 -
    T 5 3 0 - T 5 5 0 - T 5 7 0 - T 7 1 0 - T 7 3 0 - T 7 5 0 - T 7 7 0 = 0 := by
  have H := h.read (E 1 + E 3) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_1_1 h, p_1_3 h, p_1_4 h,
      p_3_1 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_2_0_4 (h : NTable8 T) : -4 - 4 * T 2 6 0 - 4 * T 6 2 0 - 4 * T 6 6 0 = 0 := by
  have H := h.read (E 2 + E 2) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_2_3_0_4 (h : NTable8 T) : -2 - T 2 6 0 - T 2 7 0 - T 3 6 0 - T 3 7 0 - T 6 2 0 -
    T 6 3 0 - T 6 6 0 - T 6 7 0 - T 7 2 0 - T 7 3 0 - T 7 6 0 - T 7 7 0 = 0 := by
  have H := h.read (E 2 + E 3) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_2_2 h, p_2_3 h, p_2_4 h,
      p_3_2 h, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add, Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem ri_3_3_0_4 (h : NTable8 T) : -4 - 4 * T 3 7 0 - 4 * T 7 3 0 - 4 * T 7 7 0 = 0 := by
  have H := h.read (E 3 + E 3) (E 0 + E 4)
  simp only [tm_add_left, tm_add_right, tm_E_E, h.row0, h.col0, p_3_3 h, p_3_4 h, p_4_4 h, Qf_add,
      Qf_E,
    Bf_add_left, Bf_add_right, Bf_E_E] at H
  simp only [sgv, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at H
  linear_combination H

theorem S_0_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 0 0 0 + sgv (0 : Fin 8) * T 0 0 0 =
      if (0 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, E, Pi.single_apply, Fin.isValue, ↓reduceIte]
  all_goals norm_num

theorem S_0_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 0 1 0 + sgv (0 : Fin 8) * T 1 0 0 =
      if (0 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 0 2 0 + sgv (0 : Fin 8) * T 2 0 0 =
      if (0 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 0 3 0 + sgv (0 : Fin 8) * T 3 0 0 =
      if (0 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 0 4 0 + sgv (0 : Fin 8) * T 4 0 0 =
      if (0 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 0 5 0 + sgv (0 : Fin 8) * T 5 0 0 =
      if (0 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 0 6 0 + sgv (0 : Fin 8) * T 6 0 0 =
      if (0 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_0_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 0 7 0 + sgv (0 : Fin 8) * T 7 0 0 =
      if (0 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 1 0 0 + sgv (1 : Fin 8) * T 0 1 0 =
      if (1 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 1 1 0 + sgv (1 : Fin 8) * T 1 1 0 =
      if (1 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, p_1_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 1 2 0 + sgv (1 : Fin 8) * T 2 1 0 =
      if (1 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, p_1_2 h, p_2_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 1 3 0 + sgv (1 : Fin 8) * T 3 1 0 =
      if (1 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, p_1_3 h, p_3_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_1_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 1 4 0 + sgv (1 : Fin 8) * T 4 1 0 =
      if (1 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, p_1_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  omega

theorem S_1_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 1 5 0 + sgv (1 : Fin 8) * T 5 1 0 =
      if (1 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  omega

theorem S_1_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 1 6 0 + sgv (1 : Fin 8) * T 6 1 0 =
      if (1 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_1_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 1 7 0 + sgv (1 : Fin 8) * T 7 1 0 =
      if (1 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  omega

theorem S_2_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 2 0 0 + sgv (2 : Fin 8) * T 0 2 0 =
      if (2 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 2 1 0 + sgv (2 : Fin 8) * T 1 2 0 =
      if (2 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, p_1_2 h, p_2_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 2 2 0 + sgv (2 : Fin 8) * T 2 2 0 =
      if (2 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, p_2_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 2 3 0 + sgv (2 : Fin 8) * T 3 2 0 =
      if (2 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, p_2_3 h, p_3_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_2_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 2 4 0 + sgv (2 : Fin 8) * T 4 2 0 =
      if (2 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, p_2_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  omega

theorem S_2_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 2 5 0 + sgv (2 : Fin 8) * T 5 2 0 =
      if (2 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_2_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 2 6 0 + sgv (2 : Fin 8) * T 6 2 0 =
      if (2 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  omega

theorem S_2_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 2 7 0 + sgv (2 : Fin 8) * T 7 2 0 =
      if (2 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  omega

theorem S_3_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 3 0 0 + sgv (3 : Fin 8) * T 0 3 0 =
      if (3 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_3_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 3 1 0 + sgv (3 : Fin 8) * T 1 3 0 =
      if (3 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, p_1_3 h, p_3_1 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_3_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 3 2 0 + sgv (3 : Fin 8) * T 2 3 0 =
      if (3 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, p_2_3 h, p_3_2 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_3_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 3 3 0 + sgv (3 : Fin 8) * T 3 3 0 =
      if (3 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, p_3_3 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_3_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 3 4 0 + sgv (3 : Fin 8) * T 4 3 0 =
      if (3 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, p_3_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_3_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 3 5 0 + sgv (3 : Fin 8) * T 5 3 0 =
      if (3 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  omega

theorem S_3_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 3 6 0 + sgv (3 : Fin 8) * T 6 3 0 =
      if (3 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  omega

theorem S_3_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 3 7 0 + sgv (3 : Fin 8) * T 7 3 0 =
      if (3 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  omega

theorem S_4_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 4 0 0 + sgv (4 : Fin 8) * T 0 4 0 =
      if (4 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_4_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 4 1 0 + sgv (4 : Fin 8) * T 1 4 0 =
      if (4 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, p_1_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  omega

theorem S_4_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 4 2 0 + sgv (4 : Fin 8) * T 2 4 0 =
      if (4 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, p_2_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  omega

theorem S_4_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 4 3 0 + sgv (4 : Fin 8) * T 3 4 0 =
      if (4 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, p_3_4 h, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_4_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 4 4 0 + sgv (4 : Fin 8) * T 4 4 0 =
      if (4 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, p_4_4 h, E, Pi.neg_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_4_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 4 5 0 + sgv (4 : Fin 8) * T 5 4 0 =
      if (4 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  omega

theorem S_4_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 4 6 0 + sgv (4 : Fin 8) * T 6 4 0 =
      if (4 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  omega

theorem S_4_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 4 7 0 + sgv (4 : Fin 8) * T 7 4 0 =
      if (4 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_5_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 5 0 0 + sgv (5 : Fin 8) * T 0 5 0 =
      if (5 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_5_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 5 1 0 + sgv (5 : Fin 8) * T 1 5 0 =
      if (5 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  omega

theorem S_5_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 5 2 0 + sgv (5 : Fin 8) * T 2 5 0 =
      if (5 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_5_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 5 3 0 + sgv (5 : Fin 8) * T 3 5 0 =
      if (5 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  omega

theorem S_5_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 5 4 0 + sgv (5 : Fin 8) * T 4 5 0 =
      if (5 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  omega

theorem S_5_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 5 5 0 + sgv (5 : Fin 8) * T 5 5 0 =
      if (5 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  omega

theorem S_5_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 5 6 0 + sgv (5 : Fin 8) * T 6 5 0 =
      if (5 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  have I_1_2_0_4 := ri_1_2_0_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  omega

theorem S_5_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 5 7 0 + sgv (5 : Fin 8) * T 7 5 0 =
      if (5 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  have I_1_3_0_4 := ri_1_3_0_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_6_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 6 0 0 + sgv (6 : Fin 8) * T 0 6 0 =
      if (6 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_6_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 6 1 0 + sgv (6 : Fin 8) * T 1 6 0 =
      if (6 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  omega

theorem S_6_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 6 2 0 + sgv (6 : Fin 8) * T 2 6 0 =
      if (6 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  omega

theorem S_6_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 6 3 0 + sgv (6 : Fin 8) * T 3 6 0 =
      if (6 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  omega

theorem S_6_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 6 4 0 + sgv (6 : Fin 8) * T 4 6 0 =
      if (6 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  omega

theorem S_6_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 6 5 0 + sgv (6 : Fin 8) * T 5 6 0 =
      if (6 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  have I_1_2_0_4 := ri_1_2_0_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  omega

theorem S_6_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 6 6 0 + sgv (6 : Fin 8) * T 6 6 0 =
      if (6 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_0_2_4_4 := ri_0_2_4_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  omega

theorem S_6_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 6 7 0 + sgv (6 : Fin 8) * T 7 6 0 =
      if (6 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  have I_2_3_0_4 := ri_2_3_0_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_7_0 (h : NTable8 T) :
    sgv (0 : Fin 8) * T 7 0 0 + sgv (7 : Fin 8) * T 0 7 0 =
      if (7 : Fin 8) = 0 then 2 else 0 := by
  simp only [sgv, h.row0, h.col0, E, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  all_goals norm_num

theorem S_7_1 (h : NTable8 T) :
    sgv (1 : Fin 8) * T 7 1 0 + sgv (7 : Fin 8) * T 1 7 0 =
      if (7 : Fin 8) = 1 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_0_4 := ri_0_2_0_4 h
  have I_0_2_2_4 := ri_0_2_2_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  omega

theorem S_7_2 (h : NTable8 T) :
    sgv (2 : Fin 8) * T 7 2 0 + sgv (7 : Fin 8) * T 2 7 0 =
      if (7 : Fin 8) = 2 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_0_4 := ri_0_1_0_4 h
  have I_0_1_1_4 := ri_0_1_1_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  omega

theorem S_7_3 (h : NTable8 T) :
    sgv (3 : Fin 8) * T 7 3 0 + sgv (7 : Fin 8) * T 3 7 0 =
      if (7 : Fin 8) = 3 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  omega

theorem S_7_4 (h : NTable8 T) :
    sgv (4 : Fin 8) * T 7 4 0 + sgv (7 : Fin 8) * T 4 7 0 =
      if (7 : Fin 8) = 4 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_7_5 (h : NTable8 T) :
    sgv (5 : Fin 8) * T 7 5 0 + sgv (7 : Fin 8) * T 5 7 0 =
      if (7 : Fin 8) = 5 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_1_2_4 := ri_0_1_2_4 h
  have I_0_1_3_4 := ri_0_1_3_4 h
  have I_0_1_4_4 := ri_0_1_4_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_1_1_0_4 := ri_1_1_0_4 h
  have I_1_3_0_4 := ri_1_3_0_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_7_6 (h : NTable8 T) :
    sgv (6 : Fin 8) * T 7 6 0 + sgv (7 : Fin 8) * T 6 7 0 =
      if (7 : Fin 8) = 6 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_2_1_4 := ri_0_2_1_4 h
  have I_0_2_3_4 := ri_0_2_3_4 h
  have I_0_3_1_4 := ri_0_3_1_4 h
  have I_0_3_2_4 := ri_0_3_2_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  have I_2_2_0_4 := ri_2_2_0_4 h
  have I_2_3_0_4 := ri_2_3_0_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_7_7 (h : NTable8 T) :
    sgv (7 : Fin 8) * T 7 7 0 + sgv (7 : Fin 8) * T 7 7 0 =
      if (7 : Fin 8) = 7 then 2 else 0 := by
  simp only [sgv, Fin.isValue, Fin.reduceEq,
    ↓reduceIte]
  have I_0_3_0_4 := ri_0_3_0_4 h
  have I_0_3_3_4 := ri_0_3_3_4 h
  have I_0_3_4_4 := ri_0_3_4_4 h
  have I_3_3_0_4 := ri_3_3_0_4 h
  omega

theorem S_all (h : NTable8 T) (i j : Fin 8) :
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
    S_1_0 h,
    S_1_1 h,
    S_1_2 h,
    S_1_3 h,
    S_1_4 h,
    S_1_5 h,
    S_1_6 h,
    S_1_7 h,
    S_2_0 h,
    S_2_1 h,
    S_2_2 h,
    S_2_3 h,
    S_2_4 h,
    S_2_5 h,
    S_2_6 h,
    S_2_7 h,
    S_3_0 h,
    S_3_1 h,
    S_3_2 h,
    S_3_3 h,
    S_3_4 h,
    S_3_5 h,
    S_3_6 h,
    S_3_7 h,
    S_4_0 h,
    S_4_1 h,
    S_4_2 h,
    S_4_3 h,
    S_4_4 h,
    S_4_5 h,
    S_4_6 h,
    S_4_7 h,
    S_5_0 h,
    S_5_1 h,
    S_5_2 h,
    S_5_3 h,
    S_5_4 h,
    S_5_5 h,
    S_5_6 h,
    S_5_7 h,
    S_6_0 h,
    S_6_1 h,
    S_6_2 h,
    S_6_3 h,
    S_6_4 h,
    S_6_5 h,
    S_6_6 h,
    S_6_7 h,
    S_7_0 h,
    S_7_1 h,
    S_7_2 h,
    S_7_3 h,
    S_7_4 h,
    S_7_5 h,
    S_7_6 h,
    S_7_7 h]

end OONorm

theorem coO_conj (x : OO) : coO (conj x) = fun k => sgv k * coO x k := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
  funext k
  fin_cases k <;> simp [coO, sgv, cd_conj_re, cd_conj_im, int_conj]

theorem conj_ell_OO : conj (⟨0, oneHH⟩ : OO) = -⟨0, oneHH⟩ := by decide

/-- **F — the new unit squares to the half-turn**, from the norm demands (octonion rung). -/
theorem norm_forces_half_turn_OO {mul : OO → OO → OO} (h : NormDemands oneHH rcO ambO mul) :
    mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ = ⟨-oneHH, 0⟩ := by
  have hl := h.lift
  have hn : mul ⟨0, oneHH⟩ (-⟨0, oneHH⟩) = -mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ :=
    map_neg (AddMonoidHom.mk' (mul ⟨0, oneHH⟩) (h.add_right ⟨0, oneHH⟩)) _
  rw [conj_ell_OO, hn] at hl
  have : mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ = -⟨oneHH, 0⟩ := by rw [← hl]; simp
  rw [this]; decide

theorem ntable_of_OO {mul : OO → OO → OO} (h : NormDemands oneHH rcO ambO mul) :
    OONorm.NTable8 (tableOf8 mul) := by
  have key : ∀ u v, tm (tableOf8 mul) u v = coO (mul (ofCoO u) (ofCoO v)) := by
    intro u v
    rw [expand coO ofCoO ofCoO_coO mul h.add_left h.add_right, coO_ofCoO, coO_ofCoO]
    rfl
  have hq : ∀ x, Qf (tableOf8 mul) (coO x) = rcO (mul x (conj x)) := by
    intro x
    have e := expand coO ofCoO ofCoO_coO mul h.add_left h.add_right x (conj x)
    have hr : rcO (mul x (conj x)) = coO (mul x (conj x)) 0 := rfl
    rw [hr, e, coO_conj, Qf_tm]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    have hr := h.reading (ofCoO u) (ofCoO v)
    rw [← hq, ← hq, ← hq, coO_ofCoO, coO_ofCoO, ← key] at hr
    exact hr
  · intro j
    show coO (mul (ofCoO (E 0)) (ofCoO (E j))) = E j
    rw [eO_zero, h.unit_left, coO_ofCoO]
  · intro i
    show coO (mul (ofCoO (E i)) (ofCoO (E 0))) = E i
    rw [eO_zero, h.unit_right, coO_ofCoO]
  · intro i j hi hj
    show coO (mul (ofCoO (E i)) (ofCoO (E j))) = coO (ofCoO (E i) * ofCoO (E j))
    rw [eO_lo i hi, eO_lo j hj, h.old_half, cd_old_half]
  · intro i hi
    show coO (mul (ofCoO (E i)) (ofCoO (E 4))) = coO (ofCoO (E i) * ofCoO (E 4))
    rw [eO_lo i hi, eO_four, h.copy, cd_copy oneHH oneHH_mul]
  · show coO (mul (ofCoO (E 4)) (ofCoO (E 4))) = coO (ofCoO (E 4) * ofCoO (E 4))
    rw [eO_four, norm_forces_half_turn_OO h, cd_half_turn oneHH oneHH_mul conj_oneHH]

/-- **F — the norm demands give the setting of §2** (octonion rung): the real coordinate of a
passage composed with its reversal is the sum of the squares of its coordinates. -/
theorem setting_OO {mul : OO → OO → OO} (h : NormDemands oneHH rcO ambO mul) :
    Setting coO ofCoO mul conj (⟨oneHH, 0⟩ : OO) := by
  have hT := ntable_of_OO h
  have hq : ∀ x, Qf (tableOf8 mul) (coO x) = rcO (mul x (conj x)) := by
    intro x
    have e := expand coO ofCoO ofCoO_coO mul h.add_left h.add_right x (conj x)
    have hr : rcO (mul x (conj x)) = coO (mul x (conj x)) 0 := rfl
    rw [hr, e, coO_conj, Qf_tm]
    rfl
  refine ⟨ofCoO_coO, coO_ofCoO, h.add_left, h.add_right, by decide, h.unit_left, h.unit_right,
      coO_conj,
    ?_, fun x y => h.reading x y, ?_⟩
  · intro x k hk
    rw [h.real x]
    generalize rcO (mul x (conj x)) = r
    fin_cases k
    · exact absurd rfl hk
    all_goals rfl
  · intro x
    show rcO (mul x (conj x)) = _
    rw [← hq, Qf_eq_sumsq _ (OONorm.S_all hT)]

/-- **F — crossing the new unit reverses what crosses**, from the norm demands (octonion rung). -/
theorem norm_forces_reversal_OO {mul : OO → OO → OO} (h : NormDemands oneHH rcO ambO mul) (a : HH) :
    mul ⟨0, oneHH⟩ ⟨a, 0⟩ = ⟨0, conj a⟩ := by
  have s := setting_OO h
  have hE : coO (⟨0, oneHH⟩ : OO) = E 4 := by decide
  have hpx : ip coO (⟨0, oneHH⟩ : OO) (⟨a, 0⟩ - coO ⟨a, 0⟩ 0 • (⟨oneHH, 0⟩ : OO)) = 0 := by
    simp only [ip, hE, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [coO]
  rw [s.crossing_reverses _ _ (by rw [hE]; decide) hpx]
  have hc : conj (⟨a, 0⟩ : OO) = ⟨conj a, 0⟩ := by ext <;> simp [cd_conj_re, cd_conj_im]
  rw [hc, h.copy]

/-- **F — THE PRODUCT IS FORCED BY ITS NORM READING** (octonion rung). A product on `OO`
meeting the norm demands — additive, unital, the old half multiplying as `HH`,
    the new half the copy,
a passage composed with its reversal landing at the ambient, the real coordinate of that passage a
reading, and the new unit composed with its reversal the unit — is the doubling product. -/
theorem the_product_is_forced_by_its_norm_reading_OO (mul : OO → OO → OO)
    (h : NormDemands oneHH rcO ambO mul) : ∀ x y, mul x y = x * y :=
  the_product_is_forced_OO mul ⟨h.add_left, h.add_right, h.unit_left, h.unit_right, h.old_half,
      h.copy,
    norm_forces_half_turn_OO h, norm_forces_reversal_OO h⟩ (setting_OO h).left_floor
    (setting_OO h).right_floor

/-! ## §6 — the doubling product meets the norm demands -/

/-- **F — the doubling product on `HH` meets the norm demands.** -/
theorem cd_meets_norm_HH : NormDemands oneCC rcH ambH (fun x y : HH => x * y) where
  add_left x y z := add_mul x y z
  add_right x y z := mul_add x y z
  unit_left := cd_unit_left oneCC oneCC_mul mul_oneCC
  unit_right := cd_unit_right oneCC mul_oneCC conj_oneCC
  old_half := cd_old_half
  copy := cd_copy oneCC oneCC_mul
  real x := by
    show x * conj x = ambH (rcH (x * conj x))
    rw [mul_conj_HH]; rfl
  reading x y := by
    show rcH ((x * y) * conj (x * y)) = rcH (x * conj x) * rcH (y * conj y)
    rw [mul_conj_HH, mul_conj_HH, mul_conj_HH]
    simp only [rcH]
    obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
    obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := y
    simp only [re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, int_conj]
    ring
  lift := by decide

/-- **F — the doubling product on `OO` meets the norm demands**; the reading is the shipped
`normOO_mul`. -/
theorem cd_meets_norm_OO : NormDemands oneHH rcO ambO (fun x y : OO => x * y) where
  add_left x y z := add_mul x y z
  add_right x y z := mul_add x y z
  unit_left := cd_unit_left oneHH oneHH_mul mul_oneHH
  unit_right := cd_unit_right oneHH mul_oneHH conj_oneHH
  old_half := cd_old_half
  copy := cd_copy oneHH oneHH_mul
  real x := by
    show x * conj x = ambO (rcO (x * conj x))
    rw [mul_conj_OO]; rfl
  reading x y := by
    show rcO ((x * y) * conj (x * y)) = rcO (x * conj x) * rcO (y * conj y)
    rw [mul_conj_OO, mul_conj_OO, mul_conj_OO]
    exact RET.Convergence.TheZeroDivisorIsTheBreakCancelling.normOO_mul x y
  lift := by decide

/-! ## §7 — the lift is load-bearing: the split doubling -/

/-- The **split doubling** `⟨a, b⟩⟨c, d⟩ = ⟨ac + conj(d)·b, d·a + b·conj(c)⟩`. -/
def splitMul {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] (x y : CD A) : CD A :=
  ⟨x.re * y.re + conj y.im * x.im, y.im * x.re + x.im * conj y.re⟩

/-- **F — the split doubling meets every norm demand but the lift** (quaternion rung): it is
additive, unital, multiplies the old half as `CC`, makes the new half the copy, a passage composed
with its reversal lands at the ambient and is a reading; the new unit composed with its reversal is
the negative of the unit, and it is not the doubling product. -/
theorem the_split_doubling_drops_only_the_lift_HH :
    (∀ x y z : HH, splitMul (x + y) z = splitMul x z + splitMul y z) ∧
    (∀ x y z : HH, splitMul x (y + z) = splitMul x y + splitMul x z) ∧
    (∀ x : HH, splitMul ⟨oneCC, 0⟩ x = x) ∧ (∀ x : HH, splitMul x ⟨oneCC, 0⟩ = x) ∧
    (∀ a c : CC, splitMul (⟨a, 0⟩ : HH) ⟨c, 0⟩ = ⟨a * c, 0⟩) ∧
    (∀ a : CC, splitMul (⟨a, 0⟩ : HH) ⟨0, oneCC⟩ = ⟨0, a⟩) ∧
    (∀ x : HH, splitMul x (conj x) = ambH (rcH (splitMul x (conj x)))) ∧
    (∀ x y : HH, rcH (splitMul (splitMul x y) (conj (splitMul x y))) =
      rcH (splitMul x (conj x)) * rcH (splitMul y (conj y))) ∧
    splitMul (⟨0, oneCC⟩ : HH) (conj ⟨0, oneCC⟩) = -⟨oneCC, 0⟩ ∧
    ¬ (∀ x y : HH, splitMul x y = x * y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · intro x y z; unfold splitMul
    apply CD.ext <;> simp only [re_add, im_add, add_mul, mul_add] <;> abel
  · intro x y z; unfold splitMul
    apply CD.ext <;> simp only [re_add, im_add, add_mul, mul_add, StarConj.conj_add] <;> abel
  · intro x; unfold splitMul; ext <;> simp [oneCC_mul, mul_oneCC]
  · intro x; unfold splitMul; ext <;> simp [mul_oneCC, conj_oneCC, StarConj.conj_zero]
  · intro a c; unfold splitMul; ext <;> simp [StarConj.conj_zero]
  · intro a; unfold splitMul; ext <;> simp [oneCC_mul, StarConj.conj_zero]
  · intro x
    obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
    unfold splitMul ambH rcH
    refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
      simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_conj_re, cd_conj_im, int_conj,
          re_zero, im_zero] <;> ring
  · intro x y
    obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
    obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := y
    unfold splitMul rcH
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_conj_re,
      cd_conj_im, int_conj]
    ring
  · intro h; exact absurd (h ⟨0, oneCC⟩ ⟨0, oneCC⟩) (by decide)

/-- **F — the split doubling meets every norm demand but the lift** (octonion rung): it is
additive, unital, multiplies the old half as `HH`, makes the new half the copy, a passage composed
with its reversal lands at the ambient and is a reading; the new unit composed with its reversal is
the negative of the unit, and it is not the doubling product. -/
theorem the_split_doubling_drops_only_the_lift_OO :
    (∀ x y z : OO, splitMul (x + y) z = splitMul x z + splitMul y z) ∧
    (∀ x y z : OO, splitMul x (y + z) = splitMul x y + splitMul x z) ∧
    (∀ x : OO, splitMul ⟨oneHH, 0⟩ x = x) ∧ (∀ x : OO, splitMul x ⟨oneHH, 0⟩ = x) ∧
    (∀ a c : HH, splitMul (⟨a, 0⟩ : OO) ⟨c, 0⟩ = ⟨a * c, 0⟩) ∧
    (∀ a : HH, splitMul (⟨a, 0⟩ : OO) ⟨0, oneHH⟩ = ⟨0, a⟩) ∧
    (∀ x : OO, splitMul x (conj x) = ambO (rcO (splitMul x (conj x)))) ∧
    (∀ x y : OO, rcO (splitMul (splitMul x y) (conj (splitMul x y))) =
      rcO (splitMul x (conj x)) * rcO (splitMul y (conj y))) ∧
    splitMul (⟨0, oneHH⟩ : OO) (conj ⟨0, oneHH⟩) = -⟨oneHH, 0⟩ ∧
    ¬ (∀ x y : OO, splitMul x y = x * y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · intro x y z; unfold splitMul
    apply CD.ext <;> simp only [re_add, im_add, add_mul, mul_add] <;> abel
  · intro x y z; unfold splitMul
    apply CD.ext <;> simp only [re_add, im_add, add_mul, mul_add, StarConj.conj_add] <;> abel
  · intro x; unfold splitMul; ext <;> simp [oneHH_mul, mul_oneHH]
  · intro x; unfold splitMul; ext <;> simp [mul_oneHH, conj_oneHH, StarConj.conj_zero]
  · intro a c; unfold splitMul; ext <;> simp [StarConj.conj_zero]
  · intro a; unfold splitMul; ext <;> simp [oneHH_mul, StarConj.conj_zero]
  · intro x
    obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
    unfold splitMul ambO rcO
    refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
      simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
        cd_conj_re, cd_conj_im, int_conj, re_zero, im_zero] <;> ring
  · intro x y
    obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := x
    obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := y
    unfold splitMul rcO
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub, cd_conj_re,
      cd_conj_im, int_conj]
    ring
  · intro h; exact absurd (h ⟨0, oneHH⟩ ⟨0, oneHH⟩) (by decide)

/-! ## §8 — convergence with the floor route -/

/-- **F — the norm route and the floor route meet** (quaternion rung): a product on `HH` meets the
norm demands exactly when it meets the demands of `TheDoublingProductIsForced` and both floors. -/
theorem norm_iff_floor_HH (mul : HH → HH → HH) :
    NormDemands oneCC rcH ambH mul ↔ (Demands oneCC mul ∧ LeftFloor mul ∧ RightFloor mul) := by
  constructor
  · intro h
    have e : mul = fun x y => x * y :=
      funext fun x => funext fun y => the_product_is_forced_by_its_norm_reading_HH mul h x y
    subst e
    exact ⟨cd_meets_HH.1, cd_meets_HH.2, fun x y =>
      RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.quaternions_associate y x x⟩
  · rintro ⟨hd, hl, -⟩
    have e : mul = fun x y => x * y :=
      funext fun x => funext fun y => the_product_is_forced_HH mul hd hl x y
    subst e
    exact cd_meets_norm_HH

/-- **F — the norm route and the floor route meet** (octonion rung). -/
theorem norm_iff_floor_OO (mul : OO → OO → OO) :
    NormDemands oneHH rcO ambO mul ↔ (Demands oneHH mul ∧ LeftFloor mul ∧ RightFloor mul) := by
  constructor
  · intro h
    have e : mul = fun x y => x * y :=
      funext fun x => funext fun y => the_product_is_forced_by_its_norm_reading_OO mul h x y
    subst e
    exact cd_meets_OO
  · rintro ⟨hd, hl, hr⟩
    have e : mul = fun x y => x * y :=
      funext fun x => funext fun y => the_product_is_forced_OO mul hd hl hr x y
    subst e
    exact cd_meets_norm_OO

/-! ## §9 — capstone -/

/-- **F (capstone) — the doubling product is forced by its norm reading.**

(i) On `HH` and on `OO`, a product meets the norm demands exactly when it is the doubling product.
(ii) The norm demands give the half-turn `ℓ·ℓ = −1` and the reversal `ℓ·⟨a, 0⟩ = ⟨0, conj a⟩`.
(iii) The split doubling meets every norm demand but the lift, on `HH` and on `OO`.
(iv) On `HH` and on `OO`, the norm demands hold exactly when the demands and both floors hold. -/
theorem the_doubling_product_is_forced_by_its_norm_reading :
    (∀ mul : HH → HH → HH, NormDemands oneCC rcH ambH mul ↔ ∀ x y, mul x y = x * y) ∧
    (∀ mul : OO → OO → OO, NormDemands oneHH rcO ambO mul ↔ ∀ x y, mul x y = x * y) ∧
    (∀ mul : HH → HH → HH, NormDemands oneCC rcH ambH mul →
      mul ⟨0, oneCC⟩ ⟨0, oneCC⟩ = ⟨-oneCC, 0⟩ ∧ ∀ a, mul ⟨0, oneCC⟩ ⟨a, 0⟩ = ⟨0, conj a⟩) ∧
    (∀ mul : OO → OO → OO, NormDemands oneHH rcO ambO mul →
      mul ⟨0, oneHH⟩ ⟨0, oneHH⟩ = ⟨-oneHH, 0⟩ ∧ ∀ a, mul ⟨0, oneHH⟩ ⟨a, 0⟩ = ⟨0, conj a⟩) ∧
    (splitMul (⟨0, oneCC⟩ : HH) (conj ⟨0, oneCC⟩) = -⟨oneCC, 0⟩ ∧
      (∀ x : HH, splitMul x (conj x) = ambH (rcH (splitMul x (conj x)))) ∧
      (∀ x y : HH, rcH (splitMul (splitMul x y) (conj (splitMul x y))) =
        rcH (splitMul x (conj x)) * rcH (splitMul y (conj y)))) ∧
    (splitMul (⟨0, oneHH⟩ : OO) (conj ⟨0, oneHH⟩) = -⟨oneHH, 0⟩ ∧
      (∀ x : OO, splitMul x (conj x) = ambO (rcO (splitMul x (conj x)))) ∧
      (∀ x y : OO, rcO (splitMul (splitMul x y) (conj (splitMul x y))) =
        rcO (splitMul x (conj x)) * rcO (splitMul y (conj y)))) ∧
    (∀ mul : HH → HH → HH,
      NormDemands oneCC rcH ambH mul ↔ (Demands oneCC mul ∧ LeftFloor mul ∧ RightFloor mul)) ∧
    (∀ mul : OO → OO → OO,
      NormDemands oneHH rcO ambO mul ↔ (Demands oneHH mul ∧ LeftFloor mul ∧ RightFloor mul)) := by
  obtain ⟨-, -, -, -, -, -, hre, hrd, hl, -⟩ := the_split_doubling_drops_only_the_lift_HH
  obtain ⟨-, -, -, -, -, -, hre', hrd', hl', -⟩ := the_split_doubling_drops_only_the_lift_OO
  refine ⟨?_, ?_, fun mul h => ⟨norm_forces_half_turn_HH h, norm_forces_reversal_HH h⟩,
    fun mul h => ⟨norm_forces_half_turn_OO h, norm_forces_reversal_OO h⟩, ⟨hl, hre, hrd⟩,
    ⟨hl', hre', hrd'⟩, norm_iff_floor_HH, norm_iff_floor_OO⟩
  · intro mul
    refine ⟨the_product_is_forced_by_its_norm_reading_HH mul, fun h => ?_⟩
    have e : mul = fun x y => x * y := funext fun x => funext fun y => h x y
    subst e; exact cd_meets_norm_HH
  · intro mul
    refine ⟨the_product_is_forced_by_its_norm_reading_OO mul, fun h => ?_⟩
    have e : mul = fun x y => x * y := funext fun x => funext fun y => h x y
    subst e; exact cd_meets_norm_OO

#print axioms Setting.left_floor
#print axioms Setting.right_floor
#print axioms Setting.crossing_reverses
#print axioms Qf_eq_sumsq
#print axioms setting_HH
#print axioms setting_OO
#print axioms norm_forces_half_turn_HH
#print axioms norm_forces_reversal_HH
#print axioms norm_forces_half_turn_OO
#print axioms norm_forces_reversal_OO
#print axioms the_product_is_forced_by_its_norm_reading_HH
#print axioms the_product_is_forced_by_its_norm_reading_OO
#print axioms cd_meets_norm_HH
#print axioms cd_meets_norm_OO
#print axioms the_split_doubling_drops_only_the_lift_HH
#print axioms the_split_doubling_drops_only_the_lift_OO
#print axioms norm_iff_floor_HH
#print axioms norm_iff_floor_OO
#print axioms the_doubling_product_is_forced_by_its_norm_reading

end RET.Convergence.TheDoublingProductIsForcedByItsNormReading
