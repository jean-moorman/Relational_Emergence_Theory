/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCompositeReadsAsAThird — the composing reads of the gluing basis are exactly the
  `ZMod 3` characters, given by one formula in the coordinates; every composing read into an abelian
  target factors through it; and the character group's order is the trinary's own modulus

## What this supplies

`ExactReadingCannotCarryGeneration` proves that a delivery which is a *reading of its composite* must
carry composition to composition, and that a width read off a composite's order is not one. It does
not say what the reading then IS. This module does, on the constructed group.

**The character is a formula, not a table.** For a Hurwitz unit stored at doubled coordinates,

  > `chi ⟨a,b,c,d⟩ = −(a·b·c·d)  (mod 3)`

and that single expression is the whole map: a Lipschitz unit has two vanishing coordinates so its
product is `0`, and a half-integer unit has all four equal to `±1` so its product is `±1`. It composes
on the nose (`chi_composes`, decided over all `24²` pairs), it is onto (`chi_surjective`), and its
three fibres have eight elements each (`fibres_are_eight_each`).

**Its kernel is exactly the commutators.** Every commutator lies in the kernel
(`commutators_are_in_the_kernel`) and — the direction that is not automatic — every kernel element is
a **single** commutator (`kernel_elements_are_commutators`), so the kernel is the commutator subgroup
and not merely a subgroup containing it.

**Hence uniqueness.** Any map from the group into an abelian target that carries composition to
composition **factors through `chi`** (`composing_read_factors_through_chi`): it is constant on the
fibres, so it carries no information the character does not. The proof needs three steps and each is
forced — a composing map kills the unit (`f_one`), inverts on inverses (`f_conj`), and therefore
annihilates every commutator (`f_kills_commutators`); the kernel being commutators does the rest,
with associativity supplied by the shipped `nu_bracketings_agree`.

So on this carrier there is one composing read up to the character group, and the character group has
**three** elements. A composite read exactly reads as a third.

## The convergence on the modulus

`WeldIsCarryNotErasure` fixes the base by three routes — the unique odd prime dividing the modulation
group's order, the unique odd prime element-order in it, and the trinary's own cardinality.
`the_character_order_is_the_base` is a fourth, and it is the one that says what a *composite* reads
as rather than what a level counts in.

## Honest scope

F (0-sorry, no `native_decide`, this module): the character and its composition, surjectivity, fibre
sizes and behaviour on inverses; both directions of the kernel-is-commutators statement; the three
steps of the factoring argument and the factoring itself, over an arbitrary `AddCommGroup` target;
and the modulus convergence.

NOT claimed: that any particular carrier in any model is this group. The theorems are about the
constructed `units` and say what a composing read of *that* carrier must be. The contrast with a
width is re-exported from `ExactReadingCannotCarryGeneration`, where it is proved.

No domain term occurs in any statement.
-/

import RET.Neuro.BranchShapeIsTheAssociator
import RET.Neuro.ExactReadingCannotCarryGeneration
import RET.Neuro.WeldIsCarryNotErasure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCompositeReadsAsAThird

open RET.Neuro.BinaryTetrahedralUnits
  (HQ mul conj units one mul_closed one_mem inv_mem mul_conj mul_one_left)
open RET.Neuro.BranchShapeIsTheAssociator (leftShape rightShape nu_bracketings_agree)

/-! ## §1 — the character, by a formula in the coordinates -/

/-- **The character.** At doubled coordinates a Lipschitz unit has two vanishing entries and a
half-integer unit has all four equal to `±1`, so the product `a·b·c·d` is `0` on the first eight and
`±1` on the other sixteen. Negated into `ZMod 3` it is the map below, and §1 proves it composes. -/
def chi (x : HQ) : ZMod 3 := -((x.a * x.b * x.c * x.d : ℤ) : ZMod 3)

/-- **F — THE CHARACTER COMPOSES.** Decided over all `24² = 576` pairs of the constructed group: the
reading of a product is the sum of the readings. This is the `Reading.compose` clause, on this
carrier. -/
theorem chi_composes : ∀ x ∈ units, ∀ y ∈ units, chi (mul x y) = chi x + chi y := by decide

/-- **F — and it sends the unit to zero**, which is the `Reading.identity` clause. -/
theorem chi_one : chi one = 0 := by decide

/-- **F — it inverts on inverses.** -/
theorem chi_conj : ∀ x ∈ units, chi (conj x) = - chi x := by decide

/-- **F — it is onto**, so the reading is not the trivial one. -/
theorem chi_surjective : ∀ v : ZMod 3, ∃ x ∈ units, chi x = v := by decide

/-- **F — and its three fibres have eight elements each.** The reading partitions the group evenly;
no value is a special case. -/
theorem fibres_are_eight_each :
    (units.filter (fun x => chi x = 0)).length = 8 ∧
    (units.filter (fun x => chi x = 1)).length = 8 ∧
    (units.filter (fun x => chi x = 2)).length = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §2 — the kernel is exactly the commutators -/

/-- The commutator of two units. -/
def comm (x y : HQ) : HQ := mul (mul x y) (mul (conj x) (conj y))

/-- **F — every commutator is in the kernel.** Immediate from the character composing into an
abelian target, and decided here directly. -/
theorem commutators_are_in_the_kernel :
    ∀ x ∈ units, ∀ y ∈ units, chi (comm x y) = 0 := by decide

/-- **F — AND EVERY KERNEL ELEMENT IS A SINGLE COMMUTATOR.** This is the direction that is not
automatic: it makes the kernel the commutator subgroup rather than some subgroup containing it, and
it is what lets the factoring argument in §3 discharge the kernel elementwise. -/
theorem kernel_elements_are_commutators :
    ∀ z ∈ units, chi z = 0 → ∃ x ∈ units, ∃ y ∈ units, comm x y = z := by decide

/-- **F — the kernel has eight elements**, so the character group has three: `24 / 8`. -/
theorem kernel_card : (units.filter (fun x => chi x = 0)).length = 8 :=
  fibres_are_eight_each.1

/-! ## §3 — uniqueness: every composing read factors through the character -/

variable {M : Type*} [AddCommGroup M]

/-- **F — a composing map kills the unit.** From `f 1 = f 1 + f 1`. -/
theorem f_one (f : HQ → M)
    (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y) : f one = 0 := by
  have h := hf one one_mem one one_mem
  rw [show mul one one = one from by decide] at h
  have h2 : f one + 0 = f one + f one := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

/-- **F — and inverts on inverses**, since a unit times its conjugate is the unit element. -/
theorem f_conj (f : HQ → M)
    (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y)
    (x : HQ) (hx : x ∈ units) : f (conj x) = - f x := by
  have h := hf x hx (conj x) (inv_mem x hx)
  rw [mul_conj x hx, f_one f hf] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- **F — SO IT ANNIHILATES EVERY COMMUTATOR.** The four readings cancel in pairs, and they may be
rearranged because the target is abelian — which is the same fact that makes a composing reading
blind to bracketing. -/
theorem f_kills_commutators (f : HQ → M)
    (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y)
    (x : HQ) (hx : x ∈ units) (y : HQ) (hy : y ∈ units) : f (comm x y) = 0 := by
  have hxy : mul x y ∈ units := mul_closed x hx y hy
  have hcx : conj x ∈ units := inv_mem x hx
  have hcy : conj y ∈ units := inv_mem y hy
  have hcc : mul (conj x) (conj y) ∈ units := mul_closed _ hcx _ hcy
  unfold comm
  rw [hf _ hxy _ hcc, hf x hx y hy, hf _ hcx _ hcy, f_conj f hf x hx, f_conj f hf y hy]
  abel

/-- **F — hence it vanishes on the whole kernel**, by §2's elementwise witness. -/
theorem f_vanishes_on_the_kernel (f : HQ → M)
    (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y)
    (z : HQ) (hz : z ∈ units) (h0 : chi z = 0) : f z = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := kernel_elements_are_commutators z hz h0
  rw [← hxy]
  exact f_kills_commutators f hf x hx y hy

/-- **F — THE FACTORING. Any composing read into an abelian target is constant on the character's
fibres.** So the character carries everything such a read can carry: on this group there is exactly
one composing read up to the character group, and the character group has three elements.

The associativity the argument needs is the shipped `nu_bracketings_agree`, which is the same
`decide` over `24³` that makes a finite composite well defined here at all. -/
theorem composing_read_factors_through_chi (f : HQ → M)
    (hf : ∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y)
    (x : HQ) (hx : x ∈ units) (y : HQ) (hy : y ∈ units) (h : chi x = chi y) :
    f x = f y := by
  have hcx : conj x ∈ units := inv_mem x hx
  have hz : mul (conj x) y ∈ units := mul_closed _ hcx y hy
  -- the connecting element lies in the kernel
  have hk : chi (mul (conj x) y) = 0 := by
    rw [chi_composes _ hcx _ hy, chi_conj x hx, ← h]
    exact neg_add_cancel _
  -- and it connects: `x · (x⁻¹ · y) = y`, by associativity and the inverse law
  have hassoc := nu_bracketings_agree x hx (conj x) hcx y hy
  have hconn : mul x (mul (conj x) y) = y := by
    unfold leftShape rightShape at hassoc
    rw [← hassoc, mul_conj x hx, mul_one_left y hy]
  have hcalc : f y = f x :=
    calc f y = f (mul x (mul (conj x) y)) := by rw [hconn]
      _ = f x + f (mul (conj x) y) := hf x hx _ hz
      _ = f x + 0 := by rw [f_vanishes_on_the_kernel f hf _ hz hk]
      _ = f x := add_zero _
  exact hcalc.symm

/-! ## §4 — the modulus, and the contrast with a width -/

/-- **F — the character group's order IS the trinary's modulus.** `WeldIsCarryNotErasure` fixes the
base by the unique odd prime dividing the modulation group's order, by the unique odd prime
element-order in it, and by the trinary's own cardinality. This is a fourth route, and it is the one
that says what a *composite* reads as rather than what a level counts in. -/
theorem the_character_order_is_the_base :
    Fintype.card (ZMod 3) = RET.Neuro.WeldIsCarryNotErasure.base := by
  rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]
  decide

/-- **F (re-exported) — and a width is not such a read.** A reading factoring through a composite's
order composes under no binary operation whatever, so the contrast is not between two candidate
readings: one of them is a reading and the other is not. -/
theorem the_width_is_not_a_composing_read :
    ¬ ∃ op : ℝ → ℝ → ℝ, ∀ x ∈ units, ∀ y ∈ units,
      (1 : ℝ) / (RET.Neuro.TwoTGateWidths.order (mul x y) : ℝ)
        = op ((1 : ℝ) / (RET.Neuro.TwoTGateWidths.order x : ℝ))
             ((1 : ℝ) / (RET.Neuro.TwoTGateWidths.order y : ℝ)) :=
  RET.Neuro.ExactReadingCannotCarryGeneration.the_width_does_not_compose

/-! ## §5 — capstone -/

/-- **F (capstone) — a composite of the gluing basis reads as a third.**

(i) The character is one formula in the coordinates, `−(a·b·c·d) mod 3`; it composes over all `576`
pairs, sends the unit to zero, inverts on inverses, is onto, and has three fibres of eight.
(ii) Its kernel is exactly the commutators — every commutator lies in it, and every kernel element is
a **single** commutator.
(iii) Therefore every composing read into an abelian target factors through it: such a read is
constant on the fibres and carries nothing the character does not. On this carrier there is one
composing read up to the character group.
(iv) The character group has three elements, and three is the trinary's own modulus — a fourth route
to it, and the one that fixes what a composite reads as.
(v) A width read off the composite's order is not a composing read under any operation at all. -/
theorem the_composite_reads_as_a_third :
    (∀ x ∈ units, ∀ y ∈ units, chi (mul x y) = chi x + chi y) ∧
    chi one = 0 ∧
    (∀ v : ZMod 3, ∃ x ∈ units, chi x = v) ∧
    ((units.filter (fun x => chi x = 0)).length = 8 ∧
      (units.filter (fun x => chi x = 1)).length = 8 ∧
      (units.filter (fun x => chi x = 2)).length = 8) ∧
    (∀ x ∈ units, ∀ y ∈ units, chi (comm x y) = 0) ∧
    (∀ z ∈ units, chi z = 0 → ∃ x ∈ units, ∃ y ∈ units, comm x y = z) ∧
    (∀ (f : HQ → ZMod 3), (∀ x ∈ units, ∀ y ∈ units, f (mul x y) = f x + f y) →
      ∀ x ∈ units, ∀ y ∈ units, chi x = chi y → f x = f y) ∧
    (Fintype.card (ZMod 3) = RET.Neuro.WeldIsCarryNotErasure.base) :=
  ⟨chi_composes, chi_one, chi_surjective, fibres_are_eight_each,
   commutators_are_in_the_kernel, kernel_elements_are_commutators,
   fun f hf x hx y hy h => composing_read_factors_through_chi f hf x hx y hy h,
   the_character_order_is_the_base⟩

/-! ## Axiom footprint -/

#print axioms chi_composes
#print axioms chi_one
#print axioms chi_conj
#print axioms chi_surjective
#print axioms fibres_are_eight_each
#print axioms commutators_are_in_the_kernel
#print axioms kernel_elements_are_commutators
#print axioms f_one
#print axioms f_conj
#print axioms f_kills_commutators
#print axioms f_vanishes_on_the_kernel
#print axioms composing_read_factors_through_chi
#print axioms the_character_order_is_the_base
#print axioms the_width_is_not_a_composing_read
#print axioms the_composite_reads_as_a_third

end RET.Neuro.TheCompositeReadsAsAThird
