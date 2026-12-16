/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BinaryTetrahedralUnits — the 24 Hurwitz units CONSTRUCTED, not attested

`P6/HurwitzQuaternions.lean` names the binary tetrahedral group `2T` in its docstring but
its theorems are about the *number* 24: `hurwitz_units_card : ℕ := 24` proved `= 24` by
`rfl`, `24 = 8 * 3`, `4! = 24`, and three "concrete Lean groups of order 24 (without
claiming any" is `2T`) — its existential witness is noted there as an encoding of the
*cyclic* group of order 24. So the group itself is never built.

This module builds it. A Hurwitz unit is represented by **twice** its coordinates, so every
entry is an integer and every check is `decide`-able:

  `⟨a,b,c,d⟩`  represents  `(a + b·i + c·j + d·k)/2`

The 24 units are the 8 Lipschitz units `(±2,0,0,0)` and permutations, together with the 16
half-integer units `(±1,±1,±1,±1)`. Multiplication of the represented quaternions is the raw
integer quaternion product halved (`(2X)(2Y) = 4XY`, and `rep (XY) = 2XY`), which lands back
on integers exactly because the set is closed.

## What is proved (all `decide`, 0-sorry, no `native_decide`)

  * `units_card` / `units_nodup` — there are exactly 24, pairwise distinct;
  * `mul_closed` — closed under multiplication: a genuine group operation, not a cardinality;
  * `one_mem`, `negOne_mem`, `mul_one_left`, `inv_mem` — unit, the mirror, and inverses;
  * `not_commutative` — `i·j ≠ j·i`: the FIRST non-commutative level (ν = ℍ), which is what
    makes composition order-dependent at all;
  * `centre_eq` — the centre is exactly `{1, −1}`: the mirror is central, so it commutes with
    every modulation and cannot be separated out as one channel among others.

## Scope

These are facts about `2T`. That `2T` is the forced carrier — the unique regular 4-polytope
that is both self-dual and has a vertex set closed under quaternion multiplication — is NOT
formalized here; it needs a classification of regular 4-polytopes and is left as prose rather
than given a `Unit` marker. No claim about any domain reading is made in this file.
-/

import Mathlib.Tactic

namespace RET.Neuro.BinaryTetrahedralUnits

/-- A Hurwitz unit, represented by **twice** its coordinates:
`⟨a,b,c,d⟩` is the quaternion `(a + b·i + c·j + d·k)/2`. -/
structure HQ where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq, Repr

/-- Multiplication. The raw integer quaternion product of the doubled coordinates is
`(2X)(2Y) = 4XY`, and the representation of `XY` is `2XY`, so the product is halved.
The halving is exact on the unit set (`mul_closed`). -/
def mul (x y : HQ) : HQ :=
  ⟨(x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2,
   (x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2,
   (x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2,
   (x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2⟩

/-- Quaternion conjugate — the inverse of a unit. -/
def conj (x : HQ) : HQ := ⟨x.a, -x.b, -x.c, -x.d⟩

/-- The unit `1`. -/
def one : HQ := ⟨2, 0, 0, 0⟩

/-- The mirror `−1` — the non-reinforcing pole of the minimal binary. -/
def negOne : HQ := ⟨-2, 0, 0, 0⟩

def iU : HQ := ⟨0, 2, 0, 0⟩
def jU : HQ := ⟨0, 0, 2, 0⟩
def kU : HQ := ⟨0, 0, 0, 2⟩

/-- The 8 Lipschitz units `±1, ±i, ±j, ±k`. -/
def lipschitz : List HQ :=
  [⟨2,0,0,0⟩, ⟨-2,0,0,0⟩, ⟨0,2,0,0⟩, ⟨0,-2,0,0⟩,
   ⟨0,0,2,0⟩, ⟨0,0,-2,0⟩, ⟨0,0,0,2⟩, ⟨0,0,0,-2⟩]

/-- The 16 half-integer units `(±1±i±j±k)/2`. -/
def halfInt : List HQ :=
  (([1,-1] : List ℤ).flatMap fun a =>
    ([1,-1] : List ℤ).flatMap fun b =>
      ([1,-1] : List ℤ).flatMap fun c =>
        ([1,-1] : List ℤ).map fun d => (⟨a,b,c,d⟩ : HQ))

/-- **The 24 Hurwitz units** — the vertices of the 24-cell, the binary tetrahedral group. -/
def units : List HQ := lipschitz ++ halfInt

/-! ## §1 — there are exactly 24 of them, pairwise distinct -/

theorem units_card : units.length = 24 := by decide

theorem units_nodup : units.Nodup := by decide

/-! ## §2 — it is a GROUP: closed, unital, with inverses -/

/-- **REAL — closed under multiplication.** This is the step `HurwitzQuaternions` never
takes: not "there is a group of order 24" but "this set is closed", so the operation is
genuine. The halving in `mul` is exact throughout. -/
theorem mul_closed : ∀ x ∈ units, ∀ y ∈ units, mul x y ∈ units := by decide

theorem one_mem : one ∈ units := by decide

/-- **REAL — the mirror is one of the units.** `−1` is internal and occupiable, not an
excluded state. -/
theorem negOne_mem : negOne ∈ units := by decide

theorem mul_one_left : ∀ x ∈ units, mul one x = x := by decide

theorem mul_one_right : ∀ x ∈ units, mul x one = x := by decide

/-- **REAL — every unit has its conjugate as a two-sided inverse, and it is a unit.** -/
theorem inv_mem : ∀ x ∈ units, conj x ∈ units := by decide

theorem mul_conj : ∀ x ∈ units, mul x (conj x) = one := by decide

theorem conj_mul : ∀ x ∈ units, mul (conj x) x = one := by decide

/-! ## §3 — non-commutative: order carries content -/

/-- **REAL — the group is NOT commutative**: `i·j ≠ j·i`. This is ν, the first
non-commutative Cayley–Dickson level; it is what makes the order of a composition carry
content at all, and it is exactly what η cannot supply. -/
theorem not_commutative : mul iU jU ≠ mul jU iU := by decide

theorem exists_noncommuting : ∃ x ∈ units, ∃ y ∈ units, mul x y ≠ mul y x :=
  ⟨iU, by decide, jU, by decide, not_commutative⟩

/-! ## §4 — the centre is exactly the minimal binary `{1, −1}` -/

/-- Central: commutes with every unit. -/
def IsCentral (z : HQ) : Prop := ∀ x ∈ units, mul z x = mul x z

instance (z : HQ) : Decidable (IsCentral z) := by unfold IsCentral; infer_instance

/-- **REAL — the centre is exactly `{1, −1}`.** The mirror `−1` is CENTRAL: it commutes
with every element of the group, so it is not one modulation among the others — it is the
one operation available uniformly to all of them. That is why it cannot be separated out,
and why quotienting by it does not leave a group of the same kind. -/
theorem centre_eq : ∀ z ∈ units, IsCentral z ↔ (z = one ∨ z = negOne) := by decide

/-- **REAL — the centre has exactly two elements.** -/
theorem centre_card :
    (units.filter (fun z => decide (IsCentral z))).length = 2 := by decide

/-! ## §5 — capstone -/

/-- **REAL (assembled) — the 24 Hurwitz units form a non-commutative group whose centre is
the minimal binary.** Constructed, not attested: 24 distinct elements, closed under
multiplication, unital, with inverses; non-commutative (`i·j ≠ j·i`, the ν level); centre
exactly `{1, −1}`. -/
theorem binary_tetrahedral_units :
    units.length = 24 ∧
    units.Nodup ∧
    (∀ x ∈ units, ∀ y ∈ units, mul x y ∈ units) ∧
    (∀ x ∈ units, mul one x = x ∧ mul x one = x) ∧
    (∀ x ∈ units, conj x ∈ units ∧ mul x (conj x) = one) ∧
    mul iU jU ≠ mul jU iU ∧
    (∀ z ∈ units, IsCentral z ↔ (z = one ∨ z = negOne)) :=
  ⟨units_card, units_nodup, mul_closed,
   fun x hx => ⟨mul_one_left x hx, mul_one_right x hx⟩,
   fun x hx => ⟨inv_mem x hx, mul_conj x hx⟩,
   not_commutative, centre_eq⟩

#print axioms units_card
#print axioms mul_closed
#print axioms not_commutative
#print axioms centre_eq
#print axioms binary_tetrahedral_units

end RET.Neuro.BinaryTetrahedralUnits
