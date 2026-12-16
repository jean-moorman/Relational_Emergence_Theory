/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBreakIsWhatTheNextDoublingLoses — the doubled algebra's alternativity defect IS the seed's
  associator; so the associative quaternions give an octonion defect of zero, and the depth-3 break
  `associator e₁ e₂ eL ≠ 0` makes the sedenions non-alternative

## The law

For the doubling `CD`, with `x = ⟨a, b⟩` and `y = ⟨c, 0⟩`, the imaginary part of the left
alternativity defect `(x·x)·y − x·(x·y)` is the seed's associator:

  > `((x·x)·y − x·(x·y)).im = associator b (conj c) (conj a)`.

It is a polynomial identity in the components, proved at two rungs:

* **quaternions → octonions** (`octonion_defect_is_the_quaternion_associator`). The quaternions
  associate (`quaternions_associate`), so the defect's imaginary part is zero
  (`the_associative_seed_gives_no_defect`).
* **octonions → sedenions** (`sedenion_defect_is_the_octonion_associator`). Octonion conjugation is
  an involution (`conj_conj_OO`), so every octonion triple is reached as `(b, conj c, conj a)`. Hence
  if the sedenions were left alternative, every octonion associator would vanish
  (`sedenion_alternative_forces_octonion_associative`) — and the shipped break is a nonzero one.

**So the sedenions are not left alternative, and the reason is the depth-3 break**
(`the_break_makes_the_sedenions_non_alternative`): the octonion associator of `e₁, e₂, eL` is the
defect of the sedenions `⟨conj eL, e₁⟩` and `⟨conj e₂, 0⟩`. The same law that returns zero one rung
down, where the seed associates, returns the break one rung up.

No domain term occurs in any statement.
-/

import RET.Convergence.TheGluingFloorHoldsForEveryPair

set_option linter.unusedVariables false

namespace RET.Convergence.TheBreakIsWhatTheNextDoublingLoses

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO e1 e2 eL re_mul im_mul re_add im_add re_neg im_neg re_zero im_zero
   associator_e1_e2_eL_ne_zero)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  renaming associator → octAssociator
open RET.Convergence.TheGluingFloorHoldsForEveryPair
  (cd_re_sub cd_im_sub cd_conj_re cd_conj_im int_conj)

/-- The **sedenions**: the doubling of the octonions. -/
abbrev SS := CD OO

/-! ## §1 — one rung down: the quaternion seed associates, and the octonion defect is its
associator -/

/-- The associator of the quaternion seed. -/
def hhAssociator (x y z : HH) : HH := (x * y) * z - x * (y * z)

set_option maxHeartbeats 4000000 in
/-- **F — the quaternions associate**, for all elements: a polynomial identity in their integer
components. -/
theorem quaternions_associate (x y z : HH) : (x * y) * z = x * (y * z) := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := x
  obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := y
  obtain ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩ := z
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, re_add, im_add, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj] <;> ring

set_option maxHeartbeats 8000000 in
/-- **F — THE LAW, at the quaternion → octonion rung.** The octonion left-alternativity defect at
`⟨a, b⟩`, `⟨c, 0⟩` has imaginary part the quaternion associator of `b, conj c, conj a`. -/
theorem octonion_defect_is_the_quaternion_associator (a b c : HH) :
    (((⟨a, b⟩ : OO) * ⟨a, b⟩) * ⟨c, 0⟩ - (⟨a, b⟩ : OO) * ((⟨a, b⟩ : OO) * ⟨c, 0⟩)).im
      = hhAssociator b (conj c) (conj a) := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := a
  obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := b
  obtain ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩ := c
  unfold hhAssociator
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj, re_zero, im_zero] <;> ring

/-- **F — so the associative seed gives no defect there.** -/
theorem the_associative_seed_gives_no_defect (a b c : HH) :
    (((⟨a, b⟩ : OO) * ⟨a, b⟩) * ⟨c, 0⟩ - (⟨a, b⟩ : OO) * ((⟨a, b⟩ : OO) * ⟨c, 0⟩)).im = 0 := by
  rw [octonion_defect_is_the_quaternion_associator]
  unfold hhAssociator
  rw [quaternions_associate, sub_self]

/-! ## §2 — one rung up: the octonion seed does not associate, and the sedenion defect is its
associator -/

set_option maxHeartbeats 8000000 in
/-- **F — THE LAW, at the octonion → sedenion rung.** The same identity: the sedenion
left-alternativity defect at `⟨a, b⟩`, `⟨c, 0⟩` has imaginary part the octonion associator of
`b, conj c, conj a`, for all octonions `a, b, c`. -/
theorem sedenion_defect_is_the_octonion_associator (a b c : OO) :
    (((⟨a, b⟩ : SS) * ⟨a, b⟩) * ⟨c, 0⟩ - (⟨a, b⟩ : SS) * ((⟨a, b⟩ : SS) * ⟨c, 0⟩)).im
      = octAssociator b (conj c) (conj a) := by
  obtain ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ := a
  obtain ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ := b
  obtain ⟨⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩, ⟨⟨c4, c5⟩, ⟨c6, c7⟩⟩⟩ := c
  unfold octAssociator
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [re_mul, im_mul, re_add, im_add, re_neg, im_neg, cd_re_sub, cd_im_sub,
      cd_conj_re, cd_conj_im, int_conj, re_zero, im_zero] <;> ring

/-- **F — octonion conjugation is an involution**, so every octonion is a conjugate. -/
theorem conj_conj_OO (x : OO) : conj (conj x) = x := by
  obtain ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩ := x
  refine CD.ext (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) (CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_)) <;>
    simp only [cd_conj_re, cd_conj_im, int_conj, neg_neg]

/-- **F — IF THE SEDENIONS WERE LEFT ALTERNATIVE, THE OCTONIONS WOULD ASSOCIATE.** Every octonion
triple `(p, q, r)` is `(b, conj c, conj a)` at `a = conj r`, `c = conj q`, and there the defect's
imaginary part is exactly its associator. -/
theorem sedenion_alternative_forces_octonion_associative
    (h : ∀ x y : SS, (x * x) * y = x * (x * y)) (p q r : OO) :
    octAssociator p q r = 0 := by
  have hd := sedenion_defect_is_the_octonion_associator (conj r) p (conj q)
  rw [conj_conj_OO, conj_conj_OO, h, sub_self] at hd
  exact hd.symm

/-- **F — THE BREAK MAKES THE SEDENIONS NON-ALTERNATIVE.** The depth-3 associator
`associator e₁ e₂ eL ≠ 0` is the imaginary part of the sedenion defect at `⟨conj eL, e₁⟩`,
`⟨conj e₂, 0⟩`; so left alternativity fails at depth 4, and fails because of the break. -/
theorem the_break_makes_the_sedenions_non_alternative :
    ¬ ∀ x y : SS, (x * x) * y = x * (x * y) :=
  fun h => associator_e1_e2_eL_ne_zero (sedenion_alternative_forces_octonion_associative h e1 e2 eL)

/-- **F — the witness, named.** The defect at the two sedenions built from the break's triple has
imaginary part the break itself. -/
theorem the_defect_at_the_break_is_the_break :
    (((⟨conj eL, e1⟩ : SS) * ⟨conj eL, e1⟩) * ⟨conj e2, 0⟩
        - (⟨conj eL, e1⟩ : SS) * ((⟨conj eL, e1⟩ : SS) * ⟨conj e2, 0⟩)).im
      = octAssociator e1 e2 eL := by
  rw [sedenion_defect_is_the_octonion_associator, conj_conj_OO, conj_conj_OO]

/-! ## §3 — capstone -/

/-- **F (capstone) — the break is what the next doubling loses.**

(i) The doubling's left-alternativity defect at `⟨a, b⟩`, `⟨c, 0⟩` has imaginary part the seed's
associator of `b, conj c, conj a` — at the quaternion → octonion rung and at the octonion → sedenion
rung.
(ii) The quaternions associate, so there the defect vanishes.
(iii) Octonion conjugation is an involution, so sedenion left alternativity would make every octonion
associator vanish.
(iv) The depth-3 associator `associator e₁ e₂ eL` is nonzero, and it is the defect at the sedenions
built from its own triple; so the sedenions are not left alternative. -/
theorem the_break_is_what_the_next_doubling_loses :
    (∀ a b c : HH,
      (((⟨a, b⟩ : OO) * ⟨a, b⟩) * ⟨c, 0⟩ - (⟨a, b⟩ : OO) * ((⟨a, b⟩ : OO) * ⟨c, 0⟩)).im
        = hhAssociator b (conj c) (conj a)) ∧
    (∀ x y z : HH, (x * y) * z = x * (y * z)) ∧
    (∀ a b c : OO,
      (((⟨a, b⟩ : SS) * ⟨a, b⟩) * ⟨c, 0⟩ - (⟨a, b⟩ : SS) * ((⟨a, b⟩ : SS) * ⟨c, 0⟩)).im
        = octAssociator b (conj c) (conj a)) ∧
    ((∀ x y : SS, (x * x) * y = x * (x * y)) → ∀ p q r : OO, octAssociator p q r = 0) ∧
    (((⟨conj eL, e1⟩ : SS) * ⟨conj eL, e1⟩) * ⟨conj e2, 0⟩
        - (⟨conj eL, e1⟩ : SS) * ((⟨conj eL, e1⟩ : SS) * ⟨conj e2, 0⟩)).im
      = octAssociator e1 e2 eL ∧
    (octAssociator e1 e2 eL ≠ 0) ∧
    (¬ ∀ x y : SS, (x * x) * y = x * (x * y)) :=
  ⟨octonion_defect_is_the_quaternion_associator, quaternions_associate,
   sedenion_defect_is_the_octonion_associator,
   sedenion_alternative_forces_octonion_associative,
   the_defect_at_the_break_is_the_break, associator_e1_e2_eL_ne_zero,
   the_break_makes_the_sedenions_non_alternative⟩

/-! ## Axiom footprint -/

#print axioms quaternions_associate
#print axioms octonion_defect_is_the_quaternion_associator
#print axioms the_associative_seed_gives_no_defect
#print axioms sedenion_defect_is_the_octonion_associator
#print axioms conj_conj_OO
#print axioms sedenion_alternative_forces_octonion_associative
#print axioms the_break_makes_the_sedenions_non_alternative
#print axioms the_defect_at_the_break_is_the_break
#print axioms the_break_is_what_the_next_doubling_loses

end RET.Convergence.TheBreakIsWhatTheNextDoublingLoses
