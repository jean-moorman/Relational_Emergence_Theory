/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.ZTwo: the minimal binary group, and its three presentations

The minimal binary modality forced by self-relation (Research Guide Part I.E)
realised concretely, with the **anchor object** and three presentations of it
carrying canonical isomorphisms. This module is the Lean Tier 1 anchor for the
group-theoretic content of `π₁ˢ(𝕊) = ℤ/2` (RET-0 clause (iv);
WS3 Theorem T1).

## The anchor, retargeted 2026-09-10

The anchor is now **`Equiv.Perm MinimalBinary`** — the permutation group of Move
5's own binary, whose non-identity element is Move 5's mode-swap `swapPerm`,
built from `swap_involutive`. The three presentations are spokes on it.

It was `Multiplicative (ZMod 2)`, and the change is not cosmetic. The single
isomorphism that made the old hub a hub was `zmodTwoMulEquivPermFinTwo`, and it
was discharged by Mathlib's `mulEquivOfPrimeCardEq` — the classification of
groups of prime order, carrying Lagrange, cyclicity and primality. That was the
one place the classification entered the program, since everything
group-theoretic about `ℤ/2` routes through this module. It is gone: the anchor's
isomorphisms are now built from the forced multiplication table
(`TheMinimalGroupLawIsTheReturn`), where three cells are the identity law and the
fourth is the return closing.

## The anchor and its presentations

* `Equiv.Perm MinimalBinary` — **the anchor**: Move 5's binary permuting itself.
* `Multiplicative (ZMod 2)` — the cyclic group `ℤ/2`, multiplicatively.
* `Equiv.Perm (Fin 2)`      — the symmetric group `S₂` on two letters.
* `Equiv.Perm (Unit ⊕ Unit)` — the automorphism group of the coproduct
  of two terminal objects, i.e. `Aut(1+1)` in the 1-topos of types.

## The isomorphisms, all spokes on the anchor

* `anchorMulEquivZModTwo`  : `Perm MinimalBinary ≃* Multiplicative (ZMod 2)`
* `anchorMulEquivPermFinTwo` : `Perm MinimalBinary ≃* Perm (Fin 2)`
* `anchorMulEquivPermSum`  : `Perm MinimalBinary ≃* Perm (Unit ⊕ Unit)`

the first from the forced table, the other two by transport of permutations
along a type equivalence. The previously-shipped names
(`zmodTwoMulEquivPermFinTwo`, `zmodTwoMulEquivPermSum`) are retained, now
factored through the anchor, so no consumer changes.

## What the retarget removed, and what it did not — measured, not assumed

Walked transitively, with the pre-retarget `zmodTwoMulEquivPermFinTwo` as the
control:

* **Gone everywhere:** `mulEquivOfPrimeCardEq` and `isCyclic_of_prime_card` — the
  classification of groups of prime order. That is the part that was *doing work*:
  an imported theorem about groups standing where a derivation belongs.
* **Clean:** the anchor and its two permutation spokes (`anchorMulEquivPermFinTwo`,
  `anchorMulEquivPermSum`) reach no `Nat.Prime`, no `Fact`, no field.
* **Still present on the `ZMod` spoke:** `anchorMulEquivZModTwo` and the two
  retained composites reach `ZMod.instField` and `Nat.fact_prime_two`. This is
  **not** a step in any derivation: Mathlib's `Group (Multiplicative (ZMod 2))`
  *instance* resolves through the field structure on `ZMod 2`, so any statement
  mentioning that type as a group carries it, whatever the proof. It was present
  before the retarget too. Removing it would mean dropping `Multiplicative (ZMod 2)`
  as a presentation, not changing an argument.

So primality no longer proves anything here; it survives only in the instance
graph of one of the three presentations, and the anchor is free of it.

## References

* Research Guide Part I.E (the minimal binary modality).
* WS2 Findings, RET-0 clause (iv).
* WS3 Findings, Theorem WS3-T1 (Z/2 emergence).
-/

import RET.Philosophy.TheMinimalGroupLawIsTheReturn
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Defs

namespace RET.Foundations.ZTwo

open Equiv
open RET.Philosophy.Move5MinimalBinary (MinimalBinary)
open RET.Philosophy.TheMinimalGroupLawIsTheReturn (theIsoToPerm perm_card swapPerm)

/-! ## Cardinalities -/

/-- `Nat.card (Multiplicative (ZMod 2)) = 2`. `Multiplicative` is a type
synonym, so this is `Nat.card_zmod 2` up to defeq. -/
lemma card_multiplicative_zmod_two :
    Nat.card (Multiplicative (ZMod 2)) = 2 :=
  Nat.card_zmod 2

/-- `Nat.card (Perm (Fin 2)) = 2`. Specialisation of `Nat.card_perm`
(`Nat.card (Perm α) = (Nat.card α)!`). -/
lemma card_perm_fin_two : Nat.card (Perm (Fin 2)) = 2 := by
  simp [Fintype.card_perm]

/-- `Nat.card (Perm (Unit ⊕ Unit)) = 2`. -/
lemma card_perm_unit_sum_unit : Nat.card (Perm (Unit ⊕ Unit)) = 2 := by
  simp [Fintype.card_perm]

/-! ## The anchor: the minimal binary permuting itself -/

/-- `Nat.card (Perm MinimalBinary) = 2` — the anchor's own degree. -/
lemma card_anchor : Nat.card (Perm MinimalBinary) = 2 := by
  simp [Fintype.card_perm]

/-- **The anchor ≅ ℤ/2.** Built from the forced multiplication table at two — three cells
the identity law, the fourth the return closing — not from the classification of
groups of prime order. -/
noncomputable def anchorMulEquivZModTwo :
    Perm MinimalBinary ≃* Multiplicative (ZMod 2) :=
  RET.Philosophy.TheMinimalGroupLawIsTheReturn.theIso perm_card

/-! ## S₂ ≅ Aut(1+1) -/

/-- The canonical type equivalence `Fin 2 ≃ Unit ⊕ Unit`, obtained as the
composite `Fin 2 ≃ Fin 1 ⊕ Fin 1 ≃ Unit ⊕ Unit`. -/
def finTwoEquivUnitSumUnit : Fin 2 ≃ Unit ⊕ Unit :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finOneEquiv)

/-- Any type equivalence `α ≃ β` lifts to a *group* isomorphism
`Perm α ≃* Perm β` via conjugation. The underlying type-equivalence is
Mathlib's `Equiv.permCongr`; this just packages the homomorphism property. -/
def permMulEquivCongr {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := e.permCongr
  map_mul' p q := by
    ext x
    simp [Equiv.permCongr_def, Equiv.Perm.mul_apply]

/-- `Perm (Fin 2) ≃* Perm (Unit ⊕ Unit)` (i.e. `S₂ ≅ Aut(1+1)`),
by transporting permutations along `finTwoEquivUnitSumUnit`. -/
def permFinTwoMulEquivPermSum :
    Perm (Fin 2) ≃* Perm (Unit ⊕ Unit) :=
  permMulEquivCongr finTwoEquivUnitSumUnit

/-- **The anchor ≅ S₂**, by transporting permutations along Move 5's own
`MinimalBinary ≃ Fin 2`. A relabelling of the two modes; nothing group-theoretic
is invoked. -/
def anchorMulEquivPermFinTwo : Perm MinimalBinary ≃* Perm (Fin 2) :=
  permMulEquivCongr MinimalBinary.equivFinTwo

/-- **The anchor ≅ Aut(1+1)**, by the same transport composed once more. -/
def anchorMulEquivPermSum : Perm MinimalBinary ≃* Perm (Unit ⊕ Unit) :=
  anchorMulEquivPermFinTwo.trans permFinTwoMulEquivPermSum

/-! ## Z/2 ≅ S₂ -/

/-- The canonical isomorphism `Multiplicative (ZMod 2) ≃* Perm (Fin 2)`, factored
through the anchor: the forced table on one leg, transport of permutations on the
other. No classification of prime-order groups enters. -/
noncomputable def zmodTwoMulEquivPermFinTwo :
    Multiplicative (ZMod 2) ≃* Perm (Fin 2) :=
  anchorMulEquivZModTwo.symm.trans anchorMulEquivPermFinTwo


/-! ## Composite: Z/2 ≅ Aut(1+1) -/

/-- The composite isomorphism `Multiplicative (ZMod 2) ≃* Perm (Unit ⊕ Unit)`.
Concretely: the framework's minimal binary modality, presented as the
automorphism group of `1+1` in the 1-topos of types. Factored through the anchor. -/
noncomputable def zmodTwoMulEquivPermSum :
    Multiplicative (ZMod 2) ≃* Perm (Unit ⊕ Unit) :=
  anchorMulEquivZModTwo.symm.trans anchorMulEquivPermSum

/-- **The anchor's non-identity element is Move 5's mode-swap**, re-exported so the
anchor is not an abstract two-element group but the one Move 5 forces. -/
theorem anchor_nonidentity_is_move5_swap :
    swapPerm ≠ 1 ∧ swapPerm * swapPerm = 1 :=
  ⟨RET.Philosophy.TheMinimalGroupLawIsTheReturn.swapPerm_ne_one,
   RET.Philosophy.TheMinimalGroupLawIsTheReturn.swapPerm_sq⟩

end RET.Foundations.ZTwo
