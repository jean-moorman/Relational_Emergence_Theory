/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra — at code-depth 3 the associator of three
  units is non-zero exactly when their addresses generate the code-depth-3 addresses, and otherwise
  vanishes on a plane of addresses, the code-depth-2 level among them; the associator of two
  code-depth-2 units across the third doubling's step is non-zero exactly when the two differ, every
  triple drawn from two of the three associating, and the shipped break is its negative

Depths are code-depths: the seed is `0` and the three doublings are `1, 2, 3`.

## §1 — addresses and units

A code-depth-3 address is three bits, one per doubling (`TrinaryIsTheDepthTwoBitAddress.addr3`,
third doubling first). The product of two units is, up to sign, the unit at the bitwise sum of their
addresses (`unitAt_mul`). Three addresses **generate** when every address is a sum of some of them;
they fail to exactly when they lie in a **plane**, the addresses meeting a non-null address evenly
(`not_generates_iff_in_a_plane`), and a plane is closed under the sum (`plane_closed`).

## §2 — the associator of three units

`assoc_ne_zero_iff_generates`: on all `8³` triples of the shipped associator
(`OctonionGeneratedAssociator.associator`), the associator of three units is non-zero exactly when
their addresses generate; so it vanishes exactly on the triples lying in a plane
(`assoc_eq_zero_iff_in_a_plane`). The plane of the addresses not adjoined at the third doubling is the
code-depth-2 level in the old half (`the_old_plane_is_the_code_depth_two_level`); separately, the
doubling associates exactly at code-depths up to `2`
(`TheDoublingKeepsItsFloorExactlyToItsBreak.associates_iff`). Any triple drawn from two units associates (`a_pair_associates`).

## §3 — the associator across the step

For two non-null code-depth-2 addresses `x, y` and the address `ℓ` the third doubling adjoins
(`unitAt stepAddr = eL`), `the_associator_across_the_step`: the associator `(x·ℓ)·y − x·(ℓ·y)` is
non-zero exactly when `x ≠ y`, while every triple drawn from `{x, ℓ}` or `{ℓ, y}` associates. The
shipped break `associator e₁ e₂ eL ≠ 0` is minus `(e₁·eL)·e₂ − e₁·(eL·e₂)`
(`the_break_is_minus_the_associator_across_the_step`). The code-depth-3 addresses split, disjointly, into the null address, the
`hopfStem 2` non-null code-depth-2 addresses, the step, and the step plus each of those
(`the_addresses_are_the_level_the_step_and_its_copy`, `the_block_counts`), `doublingDim 3` in all.

## §4 — the seven units as turns

Left multiplication by each of the seven non-null code-depth-3 units squares to `x ↦ −x`, and those by
two distinct ones anticommute, on every octonion (`the_seven_units_are_anticommuting_turns`, from the
left floor linearized). At code-depth 4 the left multiplications by `e₁` and `e₁₀` fail to anticommute
(`the_next_doublings_units_do_not`).

No statement here mentions a stable stem, an image of `J`, or a homotopy group.

0-sorry, no `native_decide`.
-/

import RET.Convergence.TrinaryIsTheDepthTwoBitAddress
import RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak
import RET.Convergence.TheGluingFloorHoldsForEveryPair

namespace RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (CD CC HH OO e1 e2 eL associator_e1_e2_eL_ne_zero)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addr3 addrOf)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem doublingDim)
open RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak (Associates associates_iff)
open RET.Convergence.CayleyDicksonZeroDivisorCap (SS sedUnit)

/-- The shipped octonion associator `(x·y)·z − x·(y·z)`. -/
abbrev assoc (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-! ## §1 — the code-depth-3 addresses and their units -/

/-- A code-depth-3 address: at each of the three doublings, whether the unit is the adjoined half
(`addr3`'s bits `b2 b1 b0`, the third doubling first). -/
abbrev Addr : Type := Bool × Bool × Bool

/-- The null address. -/
def nullAddr : Addr := (false, false, false)

/-- The bitwise sum of two addresses. -/
def Addr.add (p q : Addr) : Addr := (xor p.1 q.1, xor p.2.1 q.2.1, xor p.2.2 q.2.2)

/-- The unit at an address (`TrinaryIsTheDepthTwoBitAddress.addr3`). -/
def unitAt (p : Addr) : OO := addr3 p.1 p.2.1 p.2.2

/-- **F — the product of two units is, up to sign, the unit at the sum of their addresses.** -/
theorem unitAt_mul (p q : Addr) :
    unitAt p * unitAt q = unitAt (p.add q) ∨ unitAt p * unitAt q = -unitAt (p.add q) := by
  revert p q; decide

/-- The address an address picks when a bit is set, and the null address otherwise. -/
def Addr.sel (b : Bool) (p : Addr) : Addr := if b then p else nullAddr

/-- Three addresses **generate** the address space when every address is a sum of some of them. -/
def Generates (p q r : Addr) : Prop :=
  ∀ s : Addr, ∃ a b c : Bool, s = ((Addr.sel a p).add (Addr.sel b q)).add (Addr.sel c r)

instance (p q r : Addr) : Decidable (Generates p q r) := by unfold Generates; infer_instance

/-- The parity of the bits two addresses share. -/
def Addr.dot (m p : Addr) : Bool := xor (xor (m.1 && p.1) (m.2.1 && p.2.1)) (m.2.2 && p.2.2)

/-- **F — three addresses fail to generate exactly when they lie in one plane**: the addresses a
non-null address `m` meets evenly. -/
theorem not_generates_iff_in_a_plane (p q r : Addr) :
    ¬ Generates p q r ↔
      ∃ m : Addr, m ≠ nullAddr ∧ m.dot p = false ∧ m.dot q = false ∧ m.dot r = false := by
  revert p q r; decide

/-- **F — a plane is closed under the sum**, so its units multiply among themselves up to sign. -/
theorem plane_closed (m p q : Addr) (hp : m.dot p = false) (hq : m.dot q = false) :
    m.dot (p.add q) = false := by
  revert m p q; decide

/-! ## §2 — S1: a composite of units keeps the code-depth-3 non-associativity exactly when its
addresses generate, and otherwise lies in a plane, whose units associate -/

/-- **F — THE ASSOCIATOR OF THREE UNITS IS NON-ZERO EXACTLY WHEN THEIR ADDRESSES GENERATE THE
CODE-DEPTH-3 ADDRESSES.** Checked on all `8³` triples of the shipped associator. -/
theorem assoc_ne_zero_iff_generates (p q r : Addr) :
    assoc (unitAt p) (unitAt q) (unitAt r) ≠ 0 ↔ Generates p q r := by
  revert p q r; decide

/-- **F — so it vanishes exactly when the three addresses lie in a plane.** -/
theorem assoc_eq_zero_iff_in_a_plane (p q r : Addr) :
    assoc (unitAt p) (unitAt q) (unitAt r) = 0 ↔
      ∃ m : Addr, m ≠ nullAddr ∧ m.dot p = false ∧ m.dot q = false ∧ m.dot r = false := by
  rw [← not_generates_iff_in_a_plane, ← assoc_ne_zero_iff_generates, not_not]

/-- **F — the plane of the addresses not adjoined at the third doubling is the code-depth-2 level**:
its units are the code-depth-2 units `addrOf` in the old half. -/
theorem the_old_plane_is_the_code_depth_two_level (a b : Bool) :
    unitAt (false, a, b) = (⟨addrOf (a, b), 0⟩ : OO) := by
  revert a b; decide

/-- One of two addresses, chosen by a bit. -/
def pick (p q : Addr) (b : Bool) : Addr := if b then p else q

/-- **F — two addresses never generate**, whichever three of them are taken. -/
theorem two_never_generate (p q : Addr) (i j k : Bool) :
    ¬ Generates (pick p q i) (pick p q j) (pick p q k) := by
  revert p q i j k; decide

theorem eq_pick {p q x : Addr} (h : x = p ∨ x = q) : ∃ i, x = pick p q i := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- **F — any triple drawn from two units associates**: two addresses never generate. -/
theorem a_pair_associates (p q : Addr) (x y z : Addr) (hx : x = p ∨ x = q) (hy : y = p ∨ y = q)
    (hz : z = p ∨ z = q) : assoc (unitAt x) (unitAt y) (unitAt z) = 0 := by
  obtain ⟨i, rfl⟩ := eq_pick hx
  obtain ⟨j, rfl⟩ := eq_pick hy
  obtain ⟨k, rfl⟩ := eq_pick hz
  by_contra hne
  exact two_never_generate p q i j k ((assoc_ne_zero_iff_generates _ _ _).mp hne)

/-! ## §3 — the associator of two code-depth-2 units across the third doubling's step -/

/-- The address the third doubling adjoins. -/
def stepAddr : Addr := (true, false, false)

theorem unitAt_step : unitAt stepAddr = eL := by decide

/-- The non-null addresses of the code-depth-2 level (in the old half). -/
def IsOldNonNull (p : Addr) : Prop := p.1 = false ∧ p ≠ nullAddr

instance (p : Addr) : Decidable (IsOldNonNull p) := by unfold IsOldNonNull; infer_instance

/-- **F — they number `hopfStem 2`.** -/
theorem card_oldNonNull : Fintype.card {p : Addr // IsOldNonNull p} = hopfStem 2 := by decide

/-- **F — THE ASSOCIATOR ACROSS THE STEP.** For two code-depth-2 units `x, y` and the third doubling's step `ℓ`, the
associator `(x·ℓ)·y − x·(ℓ·y)` is non-zero exactly when `x ≠ y`, while every triple drawn from
`{x, ℓ}` or from `{ℓ, y}` associates. -/
theorem the_associator_across_the_step (x y : Addr) (hx : IsOldNonNull x) (hy : IsOldNonNull y) :
    (assoc (unitAt x) eL (unitAt y) ≠ 0 ↔ x ≠ y) ∧
    (∀ a b c : Addr, (a = x ∨ a = stepAddr) → (b = x ∨ b = stepAddr) → (c = x ∨ c = stepAddr) →
      assoc (unitAt a) (unitAt b) (unitAt c) = 0) ∧
    (∀ a b c : Addr, (a = stepAddr ∨ a = y) → (b = stepAddr ∨ b = y) → (c = stepAddr ∨ c = y) →
      assoc (unitAt a) (unitAt b) (unitAt c) = 0) := by
  refine ⟨?_, fun a b c => a_pair_associates x stepAddr a b c,
    fun a b c => a_pair_associates stepAddr y a b c⟩
  rw [← unitAt_step, assoc_ne_zero_iff_generates]
  revert hx hy; revert x y; decide

/-- **F — THE SHIPPED BREAK IS MINUS THE ASSOCIATOR ACROSS THE STEP.** `associator e₁ e₂ eL`, the
code-depth-3 break, is minus the associator `(e₁·eL)·e₂ − e₁·(eL·e₂)` of the two code-depth-2 units `e₁, e₂`
across the step `eL`; both are non-zero. -/
theorem the_break_is_minus_the_associator_across_the_step :
    assoc e1 eL e2 = -assoc e1 e2 eL ∧ assoc e1 eL e2 ≠ 0 ∧ assoc e1 e2 eL ≠ 0 := by
  refine ⟨by decide, by decide, associator_e1_e2_eL_ne_zero⟩

/-- **F — the code-depth-3 addresses are the null address, the code-depth-2 level's non-null
addresses, the step, and the step plus each of those**, disjointly. -/
theorem the_addresses_are_the_level_the_step_and_its_copy (p : Addr) :
    (p = nullAddr ∨ IsOldNonNull p ∨ p = stepAddr ∨ ∃ q, IsOldNonNull q ∧ p = stepAddr.add q) ∧
    ¬ (IsOldNonNull p ∧ (p = stepAddr ∨ ∃ q, IsOldNonNull q ∧ p = stepAddr.add q)) ∧
    ¬ (p = stepAddr ∧ ∃ q, IsOldNonNull q ∧ p = stepAddr.add q) := by
  revert p; decide

/-- **F — the block counts**: one null address, `hopfStem 2` code-depth-2 non-null addresses, one
step, and `hopfStem 2` in the step's copy, together `doublingDim 3`. -/
theorem the_block_counts :
    Fintype.card {p : Addr // IsOldNonNull p} = hopfStem 2 ∧
    Fintype.card {p : Addr // ∃ q, IsOldNonNull q ∧ p = stepAddr.add q} = hopfStem 2 ∧
    1 + hopfStem 2 + 1 + hopfStem 2 = doublingDim 3 ∧
    Fintype.card Addr = doublingDim 3 := by
  refine ⟨card_oldNonNull, by decide, by decide, by decide⟩

/-! ## §4 — the seven non-null units act as anticommuting turns; at the next doubling two do not -/

/-- **F — the unit at the null address is a left unit.** -/
theorem unitAt_null_mul (x : OO) : unitAt nullAddr * x = x :=
  (RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak.rung 3).one_mul x

/-- **F — every non-null unit squares to minus the null unit.** -/
theorem unitAt_sq (p : Addr) (hp : p ≠ nullAddr) : unitAt p * unitAt p = -unitAt nullAddr := by
  revert p; decide

/-- **F — two distinct non-null units anticommute.** -/
theorem unitAt_anticommute (p q : Addr) (hp : p ≠ nullAddr) (hq : q ≠ nullAddr) (hpq : p ≠ q) :
    unitAt p * unitAt q + unitAt q * unitAt p = 0 := by
  revert p q; decide

/-- **F — the left floor, linearized**: `a·(b·x) + b·(a·x) = (a·b + b·a)·x` for all octonions
(`TheGluingFloorHoldsForEveryPair.left_alternative` at `a + b`, `a` and `b`). -/
theorem left_floor_linearized (a b x : OO) : a * (b * x) + b * (a * x) = (a * b + b * a) * x := by
  have h := RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative (a + b) x
  have ha := RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative a x
  have hb := RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative b x
  simp only [add_mul, mul_add] at h
  rw [ha, hb] at h
  rw [add_mul]
  have h2 := congrArg (fun t => t - (a * (a * x) + b * (b * x))) h
  simp only at h2
  abel_nf at h2 ⊢
  rw [h2]

/-- **F — THE SEVEN NON-NULL UNITS OF THE CODE-DEPTH-3 LEVEL ACT ON IT AS ANTICOMMUTING TURNS**: left
multiplication by each squares to `x ↦ −x`, and left multiplications by two distinct ones
anticommute, on every octonion. -/
theorem the_seven_units_are_anticommuting_turns :
    (∀ p : Addr, p ≠ nullAddr → ∀ x : OO, unitAt p * (unitAt p * x) = -x) ∧
    (∀ p q : Addr, p ≠ nullAddr → q ≠ nullAddr → p ≠ q → ∀ x : OO,
      unitAt p * (unitAt q * x) + unitAt q * (unitAt p * x) = 0) := by
  refine ⟨fun p hp x => ?_, fun p q hp hq hpq x => ?_⟩
  · rw [← RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative, unitAt_sq p hp, neg_mul,
      unitAt_null_mul]
  · rw [left_floor_linearized, unitAt_anticommute p q hp hq hpq, zero_mul]

/-- **F — at code-depth 4 two non-null units do not**: left multiplications by `e₁` and `e₁₀`
(`CayleyDicksonZeroDivisorCap.sedUnit`) fail to anticommute at `e₄`. -/
theorem the_next_doublings_units_do_not :
    sedUnit false false false true * (sedUnit true false true false * sedUnit false true false false)
      + sedUnit true false true false * (sedUnit false false false true * sedUnit false true false false)
      ≠ 0 := by decide

/-! ## §5 — capstone -/

/-- **F (capstone).** (i) The associator of three code-depth-3 units is non-zero exactly when their
addresses generate the code-depth-3 addresses, and zero exactly when they lie in a plane; the old
plane is the code-depth-2 level, and the doubling associates exactly at code-depths up to `2`. (ii)
Any triple drawn from two units associates. (iii) Across the third doubling's step, the associator of
two non-null code-depth-2 units is non-zero exactly when they differ, and the shipped break is minus
the associator of `e₁, e₂` across `eL`. -/
theorem the_associator_at_code_depth_three :
    (∀ p q r : Addr, assoc (unitAt p) (unitAt q) (unitAt r) ≠ 0 ↔ Generates p q r) ∧
    (∀ p q r : Addr, assoc (unitAt p) (unitAt q) (unitAt r) = 0 ↔
      ∃ m : Addr, m ≠ nullAddr ∧ m.dot p = false ∧ m.dot q = false ∧ m.dot r = false) ∧
    (∀ a b : Bool, unitAt (false, a, b) = (⟨addrOf (a, b), 0⟩ : OO)) ∧
    (∀ n, Associates n ↔ n ≤ 2) ∧
    (∀ p q i j k : Addr, (i = p ∨ i = q) → (j = p ∨ j = q) → (k = p ∨ k = q) →
      assoc (unitAt i) (unitAt j) (unitAt k) = 0) ∧
    (∀ x y : Addr, IsOldNonNull x → IsOldNonNull y →
      (assoc (unitAt x) eL (unitAt y) ≠ 0 ↔ x ≠ y)) ∧
    (assoc e1 eL e2 = -assoc e1 e2 eL ∧ assoc e1 eL e2 ≠ 0) :=
  ⟨assoc_ne_zero_iff_generates, assoc_eq_zero_iff_in_a_plane,
   the_old_plane_is_the_code_depth_two_level, associates_iff,
   fun p q i j k => a_pair_associates p q i j k,
   fun x y hx hy => (the_associator_across_the_step x y hx hy).1,
   ⟨the_break_is_minus_the_associator_across_the_step.1,
    the_break_is_minus_the_associator_across_the_step.2.1⟩⟩

#print axioms unitAt_mul
#print axioms not_generates_iff_in_a_plane
#print axioms plane_closed
#print axioms assoc_ne_zero_iff_generates
#print axioms assoc_eq_zero_iff_in_a_plane
#print axioms the_old_plane_is_the_code_depth_two_level
#print axioms two_never_generate
#print axioms a_pair_associates
#print axioms card_oldNonNull
#print axioms the_associator_across_the_step
#print axioms the_break_is_minus_the_associator_across_the_step
#print axioms the_addresses_are_the_level_the_step_and_its_copy
#print axioms the_block_counts

#print axioms unitAt_null_mul
#print axioms unitAt_sq
#print axioms unitAt_anticommute
#print axioms left_floor_linearized
#print axioms the_seven_units_are_anticommuting_turns
#print axioms the_next_doublings_units_do_not
#print axioms the_associator_at_code_depth_three

end RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
