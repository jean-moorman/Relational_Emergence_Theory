/-
Copyright (c) 2026 RET program. GPL-3.0.

# OctonionGeneratedAssociator

The octonions, built by ITERATING RET's own Cayley–Dickson doubling, with the
non-associativity proved as REAL content — not a `Unit` attestation.

RET's primitive doubling is the self-relation ℤ/2 conjugation split, applied
three times:
  ℤ → CD ℤ (level 1, ℂ-form: loses self-conjugacy)
  CD ℤ → CD² ℤ (level 2, ℍ-form: loses commutativity)
  CD² ℤ → CD³ ℤ = 𝕆 (level 3, 𝕆-form: loses ASSOCIATIVITY)

This module ships the integral (ℤ-form) octonions and proves, 0-sorry:
  (A) imaginary units square to −1 (sanity: it is a Cayley–Dickson algebra);
  (B) ASSOCIATIVITY SURVIVES at level 2 (a quaternion triple associates) —
      the "gluing floor" (Artin: any two octonions generate an associative
      subalgebra);
  (C) ASSOCIATIVITY FAILS at level 3: `associator a b c ≠ 0` for the three
      fresh imaginaries from the three successive doublings — the FIRST
      genuinely GENERATED RET object (content irreducible to pairwise/
      associative gluing).

The associator `a(x,y,z) = (xy)z − x(yz)` is the irreducibly THREE-WAY
relation. (B)+(C) together certify this is genuinely 𝕆 (not a random
non-associative blob): it associates pairwise and generates at the triple.

This SUPERSEDES the `Unit` attestations in `OctonionicNonAssociativityAtSigma`
(associatorNonZero, alternativeLaw, Moufang) with real theorems. It does NOT
yet build M₁₆ / G₂ / triality (downstream of the dissolution map at
`drafts/2026-06-01_nonassociative-dissolution/DISSOLUTION_MAP.md`).

Grade: REAL algebra for the non-associativity fact (not structural-shape).
-/

import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §1 — Conjugation carrier (additive, for the doubling) -/

/-- A conjugation on a non-unital non-associative ring, additive enough to
support the Cayley–Dickson doubling's ring axioms. -/
class StarConj (A : Type*) [NonUnitalNonAssocRing A] where
  conj : A → A
  conj_add : ∀ x y, conj (x + y) = conj x + conj y
  conj_neg : ∀ x, conj (-x) = -conj x

export StarConj (conj)

theorem StarConj.conj_zero {A : Type*} [NonUnitalNonAssocRing A] [StarConj A] :
    conj (0 : A) = 0 := by
  have h := StarConj.conj_add (0 : A) 0
  rw [add_zero] at h
  have h2 : conj (0 : A) + conj (0 : A) = conj (0 : A) + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

instance : StarConj ℤ where
  conj := id
  conj_add := by intro x y; rfl
  conj_neg := by intro x; rfl

/-! ## §2 — The Cayley–Dickson doubling -/

/-- The doubled type `CD A = A × A` (a NEW structure, not `Prod`, whose `Mul`
would be the wrong componentwise one). -/
structure CD (A : Type*) where
  re : A
  im : A
deriving DecidableEq

variable {A : Type*}

@[ext] theorem CD.ext {x y : CD A} (hre : x.re = y.re) (him : x.im = y.im) :
    x = y := by
  cases x; cases y; simp_all

section Data
variable [NonUnitalNonAssocRing A]

instance : Add (CD A) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Zero (CD A) := ⟨⟨0, 0⟩⟩
instance : Neg (CD A) := ⟨fun x => ⟨-x.re, -x.im⟩⟩

@[simp] theorem re_add (x y : CD A) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : CD A) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_zero : (0 : CD A).re = 0 := rfl
@[simp] theorem im_zero : (0 : CD A).im = 0 := rfl
@[simp] theorem re_neg (x : CD A) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : CD A) : (-x).im = -x.im := rfl

instance : AddCommGroup (CD A) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp

variable [StarConj A]

/-- Cayley–Dickson product: `⟨a,b⟩⟨c,d⟩ = ⟨ac − (conj d)b, da + b(conj c)⟩`.

**The primary source of its native content is `RET.Convergence.TheDoublingProductIsForced`** (cited by
name, since that module imports this one). There, on `HH` and on `OO`, a product that is additive in
each argument and unital, multiplies the old half as before, makes the new half the copy, squares the
new unit to the half-turn, reverses what crosses the new unit, and keeps the pairwise floor is proved
equal to this product, and this product is proved to meet those demands
(`the_product_is_forced_HH`, `the_product_is_forced_OO`, `the_doubling_product_is_forced`).
`RET.Convergence.TheDoublingProductIsForcedByItsNormReading` reaches the same product by a second
route: a product whose passage composed with its reversal lands at the ambient, is a reading, and
takes the new unit composed with its reversal to the unit is this product, on `HH` and on `OO`, and
those demands are equivalent to the first module's (`the_doubling_product_is_forced_by_its_norm_reading`,
`norm_iff_floor_HH`, `norm_iff_floor_OO`). `RET.Convergence.TheDoublingCannotKeepTheFloorPastTheBreak`
proves that on `SS = CD OO` no product meets either set of demands: keeping the floor forces
`associator e₁ e₂ eL = 0`, against the depth-3 break (`the_floor_cannot_be_kept_past_the_break`,
`no_norm_reading_past_the_break`). (All three are cited by name, since they import this module.)
This definition is the form those theorems characterize; native content should be cited from those
modules. -/
instance : Mul (CD A) :=
  ⟨fun x y => ⟨x.re * y.re - conj y.im * x.im, y.im * x.re + x.im * conj y.re⟩⟩

@[simp] theorem re_mul (x y : CD A) :
    (x * y).re = x.re * y.re - conj y.im * x.im := rfl
@[simp] theorem im_mul (x y : CD A) :
    (x * y).im = y.im * x.re + x.im * conj y.re := rfl

instance : NonUnitalNonAssocRing (CD A) where
  left_distrib a b c := by
    ext <;> simp only [re_mul, im_mul, re_add, im_add, StarConj.conj_add,
      mul_add, add_mul] <;> abel
  right_distrib a b c := by
    ext <;> simp only [re_mul, im_mul, re_add, im_add, mul_add, add_mul] <;> abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp [StarConj.conj_zero]

/-- Conjugation on the doubled algebra: `conj ⟨a,b⟩ = ⟨conj a, −b⟩`. -/
instance : StarConj (CD A) where
  conj x := ⟨conj x.re, -x.im⟩
  conj_add x y := by ext <;> simp [StarConj.conj_add] <;> abel
  conj_neg x := by ext <;> simp [StarConj.conj_neg]

end Data

/-! ## §3 — The tower ℤ → ℂ → ℍ → 𝕆 (integral ℤ-form) -/

abbrev CC := CD ℤ          -- level 1 (ℂ-form)
abbrev HH := CD CC         -- level 2 (ℍ-form, quaternions)
abbrev OO := CD HH         -- level 3 (𝕆-form, octonions)

/-- The associator `(xy)z − x(yz)` — the trilinear three-way relation. -/
def associator (x y z : OO) : OO := (x * y) * z - x * (y * z)

/-! ### Basis imaginary units (fresh from each doubling) -/

-- level-1 imaginary i ∈ ℂ
def iC : CC := ⟨0, 1⟩
-- the two ℍ-imaginaries: i embedded, and the new j from the ℂ→ℍ doubling
def iH : HH := ⟨iC, 0⟩
def jH : HH := ⟨0, ⟨1, 0⟩⟩
-- the three 𝕆-imaginaries used: i, j embedded, and ℓ new from the ℍ→𝕆 doubling
def e1 : OO := ⟨iH, 0⟩
def e2 : OO := ⟨jH, 0⟩
def eL : OO := ⟨0, ⟨⟨1, 0⟩, 0⟩⟩   -- ℓ = ⟨0, 1_ℍ⟩, the new octonion imaginary

/-! ## §4 — (A) imaginary units square to −1 (Cayley–Dickson sanity) -/

theorem iC_sq : iC * iC = (⟨-1, 0⟩ : CC) := by decide
theorem iH_sq : iH * iH = (⟨⟨-1, 0⟩, 0⟩ : HH) := by decide
theorem eL_sq : eL * eL = (⟨⟨⟨-1, 0⟩, 0⟩, 0⟩ : OO) := by decide

/-! ## §5 — (B) ASSOCIATIVITY SURVIVES at level 2 (the gluing floor) -/

/-- The two embedded quaternion imaginaries associate (with each other and
their product): depth-2 is associative — Artin's "pairwise gluing" floor. -/
theorem level2_associates_ij :
    (e1 * e2) * e1 = e1 * (e2 * e1) := by decide

theorem level2_associates_iij :
    (e1 * e1) * e2 = e1 * (e1 * e2) := by decide

/-! ## §6 — (C) ASSOCIATIVITY FAILS at level 3: the GENERATED object -/

/-- **The keystone.** The associator of the three fresh imaginaries (one from
each doubling) is NONZERO — content not gluable from the pairwise products.
This is the first genuinely GENERATED RET object. -/
theorem associator_e1_e2_eL_ne_zero : associator e1 e2 eL ≠ 0 := by decide

/-- The same, exhibited at one explicit component (robust witness). -/
theorem associator_e1_e2_eL_component :
    (associator e1 e2 eL).im ≠ (0 : HH) := by decide

/-! ## §7 — (D) Alternativity witness (associator alternates) -/

theorem alternativity_witness : associator e1 e1 e2 = 0 := by decide

/-! ## §8 — Package: octonions GENERATE, they do not merely glue -/

/-- 𝕆 is a non-unital non-associative ring whose associativity SURVIVES at the
pairwise/level-2 floor but FAILS at the level-3 triple — the generated object. -/
theorem octonions_generate_not_glue :
    -- level-2 associates (gluing floor):
    ((e1 * e2) * e1 = e1 * (e2 * e1)) ∧
    -- level-3 generates (nonzero associator):
    (associator e1 e2 eL ≠ 0) := by
  exact ⟨level2_associates_ij, associator_e1_e2_eL_ne_zero⟩

/-! ## R-α verification

1. **Cayley 1845 / Dickson 1919** (Cayley–Dickson doubling): the construction
   is built here from scratch on Mathlib's `NonUnitalNonAssocRing` plumbing,
   NOT imported. The doubling is RET's self-relation ℤ/2 conjugation split.
2. **Artin's theorem** (any two octonions generate an associative subalgebra):
   witnessed in spirit by §5 (level-2 associativity) — the "gluing floor".
3. **Non-associativity is REAL** (§6): `associator e1 e2 eL ≠ 0` by `decide`,
   kernel-computed over ℤ. (A)+(B)+(C) jointly certify genuine 𝕆.
4. **0-sorry / 0-new-axiom**: all proofs via `decide` / `simp` / `abel` /
   `ext`. No `native_decide` (which would add `Lean.ofReduceBool`).
5. **Scope.** Ships only the ℤ-form octonion non-associativity; Supersedes the `Unit`
   attestations in `OctonionicNonAssociativityAtSigma` with real theorems.
-/

end RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
