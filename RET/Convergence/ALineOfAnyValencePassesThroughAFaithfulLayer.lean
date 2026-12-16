/-
Copyright (c) 2026 RET program. GPL-3.0.

# ALineOfAnyValencePassesThroughAFaithfulLayer — the doubled fan of `k` corners: two rings of `k`
  corners, each corner's first face shared with its twin in the other ring and its other two faces
  with its neighbours in its own ring, the turn running one way in one ring and the other way in the
  other; for every `k` its corners are `2k`, its crossings `3k` and its passages `k + 2`, so it counts
  two; its two axial passages have exactly `k` flags each, every other passage four; and the charge of
  the passage is `2·(4 − k)`, carried entirely by the two axial passages

## §1 — the doubled fan

Flags `Bool × ZMod k × Fin 3`: the ring, the corner, the face. The turn steps the face forward in the
`false` ring and back in the `true` ring (`turn`); the crossing sends face `0` to the twin corner,
face `1` to the previous corner's face `2`, and face `2` to the next corner's face `1` (`cross`). The
passage is the turn after the crossing.

## §2 — the passage's orbits

The passage keeps a label: the `false` ring's axial passage, the `true` ring's, or one of the `k`
front passages (`label_passage`). Every flag is reached from its label's representative
(`reached_from_rep`), so two flags lie on one passage orbit exactly when their labels agree
(`sameCycle_iff`); there are `k + 2` passage orbits (`cyc_passage`).

## §3 — the counts

The corners are `2k` (`cyc_turn`) and the crossings `3k` (`cyc_cross`); so the doubled fan counts two
(`counts_two`).

## §4 — the orbit sizes and the charge

Each axial passage holds exactly `k` flags (`axial_false_card`, `axial_true_card`); each front passage
holds four (`front_card`); and the passage's charge is `2·(4 − k)` (`charge_passage`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheFrontAndTheStarCountByOneLaw
import RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc part parts mem_part sameCycle_equivalence sameCycle_of_pow)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (card_eq_mul_parts part_of_three part_of_two)
open RET.Convergence.TheFrontAndTheStarCountByOneLaw (charge one_law)

/-! ## §0 — parts read off a label -/

section labels

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {α : Type*} [DecidableEq α]

/-- **F — a part is the fibre of its label.** -/
theorem part_eq_fibre {r : Y → Y → Prop} [DecidableRel r] (L : Y → α)
    (h : ∀ x y, r x y ↔ L x = L y) (x : Y) :
    part r x = Finset.univ.filter (fun y => L y = L x) := by
  ext y
  rw [mem_part, h, Finset.mem_filter]
  simp [eq_comm]

/-- **F — the parts number the labels taken.** -/
theorem parts_eq_card_image {r : Y → Y → Prop} [DecidableRel r] (L : Y → α)
    (h : ∀ x y, r x y ↔ L x = L y) : parts r = (Finset.univ.image L).card := by
  unfold parts
  set g : α → Finset Y := fun l => Finset.univ.filter (fun y => L y = l)
  have hfun : part r = g ∘ L := funext (part_eq_fibre L h)
  rw [hfun, ← Finset.image_image]
  apply Finset.card_image_of_injOn
  intro l hl l' hl' hg
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hl
  have ha : a ∈ g (L a) := by simp [g]
  rw [hg] at ha
  simpa [g] using ha

end labels

/-! ## §0b — the face steps -/

@[simp] theorem f3_neg_one : (-1 : Fin 3) = 2 := by decide
@[simp] theorem f3_zero_sub_one : (0 : Fin 3) - 1 = 2 := by decide
@[simp] theorem f3_one_sub_one : (1 : Fin 3) - 1 = 0 := by decide
@[simp] theorem f3_two_sub_one : (2 : Fin 3) - 1 = 1 := by decide
@[simp] theorem f3_zero_add_one : (0 : Fin 3) + 1 = 1 := by decide
@[simp] theorem f3_one_add_one : (1 : Fin 3) + 1 = 2 := by decide
@[simp] theorem f3_two_add_one : (2 : Fin 3) + 1 = 0 := by decide

variable (k : ℕ) [NeZero k]

/-! ## §1 — the doubled fan -/

/-- The flags: the ring, the corner, the face. -/
abbrev Fl := Bool × ZMod k × Fin 3

/-- The turn's step. -/
def turnF : Fl k → Fl k
  | (false, i, j) => (false, i, j + 1)
  | (true, i, j) => (true, i, j - 1)

/-- The turn's step back. -/
def turnInvF : Fl k → Fl k
  | (false, i, j) => (false, i, j - 1)
  | (true, i, j) => (true, i, j + 1)

/-- The **turn**: forward in the `false` ring, back in the `true` ring. -/
def turn : Perm (Fl k) where
  toFun := turnF k
  invFun := turnInvF k
  left_inv := by rintro ⟨s, i, j⟩; cases s <;> simp [turnF, turnInvF]
  right_inv := by rintro ⟨s, i, j⟩; cases s <;> simp [turnF, turnInvF]

theorem turn_apply (x : Fl k) : turn k x = turnF k x := rfl

/-- The crossing's step. -/
def crossF : Fl k → Fl k
  | (s, i, j) => if j = 0 then (!s, i, 0) else if j = 1 then (s, i - 1, 2) else (s, i + 1, 1)

theorem crossF_crossF (x : Fl k) : crossF k (crossF k x) = x := by
  obtain ⟨s, i, j⟩ := x
  fin_cases j <;> simp [crossF]

/-- The **crossing**: face `0` to the twin, face `1` to the previous corner's face `2`, face `2` to
the next corner's face `1`. -/
def cross : Perm (Fl k) where
  toFun := crossF k
  invFun := crossF k
  left_inv := crossF_crossF k
  right_inv := crossF_crossF k

theorem cross_apply (x : Fl k) : cross k x = crossF k x := rfl

/-- The **passage**: the turn after the crossing. -/
def passage : Perm (Fl k) := turn k * cross k

theorem passage_apply (x : Fl k) : passage k x = turnF k (crossF k x) := rfl

/-! ## §2 — the passage's orbits -/

/-- The **label** of a flag: an axial passage of one ring, or one of the front passages. -/
def label : Fl k → Bool ⊕ ZMod k
  | (false, i, j) => if j = 0 then .inr i else if j = 1 then .inr (i - 1) else .inl false
  | (true, i, j) => if j = 0 then .inr (i - 1) else if j = 1 then .inl true else .inr i

/-- **F — the passage keeps the label.** -/
theorem label_passage (x : Fl k) : label k (passage k x) = label k x := by
  obtain ⟨s, i, j⟩ := x
  cases s <;> fin_cases j <;> simp [passage_apply, crossF, turnF, label]

/-- **F — so does every power of it.** -/
theorem label_pow (n : ℕ) (x : Fl k) : label k ((passage k ^ n) x) = label k x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, label_passage]

/-- **F — along the `false` ring's axial passage the corner advances by one.** -/
theorem pow_axial_false (n : ℕ) (i : ZMod k) :
    (passage k ^ n) (false, i, 2) = (false, i + n, 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, passage_apply]
      simp [crossF, turnF]
      ring

/-- **F — along the `true` ring's axial passage the corner steps back by one.** -/
theorem pow_axial_true (n : ℕ) (i : ZMod k) :
    (passage k ^ n) (true, i, 1) = (true, i - n, 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, passage_apply]
      simp [crossF, turnF]
      ring

/-- The representative of each label. -/
def rep : Bool ⊕ ZMod k → Fl k
  | .inl false => (false, 0, 2)
  | .inl true => (true, 0, 1)
  | .inr i => (false, i, 0)

/-- **F — every flag is reached from its label's representative.** -/
theorem reached_from_rep (x : Fl k) : SameCycle (passage k) (rep k (label k x)) x := by
  obtain ⟨s, i, j⟩ := x
  cases s <;> fin_cases j
  · exact SameCycle.refl _ _
  · refine sameCycle_of_pow 3 ?_
    simp [label, rep, pow_succ, Perm.mul_apply, passage_apply, crossF, turnF]
  · refine sameCycle_of_pow i.val ?_
    simp [label, rep, pow_axial_false]
  · refine sameCycle_of_pow 2 ?_
    simp [label, rep, pow_succ, Perm.mul_apply, passage_apply, crossF, turnF]
  · refine sameCycle_of_pow (-i).val ?_
    simp [label, rep, pow_axial_true]
  · refine sameCycle_of_pow 1 ?_
    simp [label, rep, passage_apply, crossF, turnF]

/-- **F — TWO FLAGS SHARE A PASSAGE ORBIT EXACTLY WHEN THEIR LABELS AGREE.** -/
theorem sameCycle_iff (x y : Fl k) : SameCycle (passage k) x y ↔ label k x = label k y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact (label_pow k n x).symm
  · intro h
    have hx := reached_from_rep k x
    have hy := reached_from_rep k y
    rw [h] at hx
    exact hx.symm.trans hy

/-- **F — the labels are all taken.** -/
theorem label_surjective : Function.Surjective (label k) := by
  rintro (b | i)
  · cases b
    · exact ⟨(false, 0, 2), by simp [label]⟩
    · exact ⟨(true, 0, 1), by simp [label]⟩
  · exact ⟨(false, i, 0), by simp [label]⟩

/-- **F — THE PASSAGE HAS `k + 2` ORBITS.** -/
theorem cyc_passage : cyc (passage k) = k + 2 := by
  unfold cyc
  rw [parts_eq_card_image (label k) (sameCycle_iff k),
    Finset.image_univ_of_surjective (label_surjective k), Finset.card_univ, Fintype.card_sum,
    Fintype.card_bool, ZMod.card]
  ring

/-! ## §3 — the counts -/

theorem card_fl : Fintype.card (Fl k) = 6 * k := by
  simp [Fintype.card_prod, ZMod.card]; ring

theorem turn_cube (x : Fl k) : turn k (turn k (turn k x)) = x := by
  obtain ⟨s, i, j⟩ := x
  cases s <;> fin_cases j <;> simp [turn_apply, turnF]

theorem turn_ne (x : Fl k) : turn k x ≠ x := by
  obtain ⟨s, i, j⟩ := x
  cases s <;> fin_cases j <;> simp [turn_apply, turnF]

theorem cross_ne (x : Fl k) : cross k x ≠ x := by
  obtain ⟨s, i, j⟩ := x
  fin_cases j <;> simp [cross_apply, crossF]

/-- **F — the corners are `2k`.** -/
theorem cyc_turn : cyc (turn k) = 2 * k := by
  have h := card_eq_mul_parts (sameCycle_equivalence (turn k)) 3
    (part_of_three (turn k) (turn_cube k) (turn_ne k))
  rw [card_fl] at h
  unfold cyc
  omega

/-- **F — the crossings are `3k`.** -/
theorem cyc_cross : cyc (cross k) = 3 * k := by
  have h := card_eq_mul_parts (sameCycle_equivalence (cross k)) 2
    (part_of_two (cross k) (crossF_crossF k) (cross_ne k))
  rw [card_fl] at h
  unfold cyc
  omega

/-- **F — THE DOUBLED FAN COUNTS TWO, for every `k`.** -/
theorem counts_two : (cyc (turn k) : ℤ) - cyc (cross k) + cyc (passage k) = 2 := by
  rw [cyc_turn, cyc_cross, cyc_passage]; push_cast; ring

/-! ## §4 — the orbit sizes and the charge -/

/-- **F — THE `false` RING'S AXIAL PASSAGE HOLDS EXACTLY `k` FLAGS.** -/
theorem axial_false_card : (part (SameCycle (passage k)) (false, 0, 2)).card = k := by
  rw [part_eq_fibre (label k) (sameCycle_iff k)]
  have : Finset.univ.filter (fun y => label k y = label k (false, 0, 2)) =
      Finset.univ.image (fun i : ZMod k => ((false, i, 2) : Fl k)) := by
    ext ⟨s, i, j⟩
    cases s <;> fin_cases j <;> simp [label]
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
    ZMod.card]

/-- **F — AND SO DOES THE `true` RING'S.** -/
theorem axial_true_card : (part (SameCycle (passage k)) (true, 0, 1)).card = k := by
  rw [part_eq_fibre (label k) (sameCycle_iff k)]
  have : Finset.univ.filter (fun y => label k y = label k (true, 0, 1)) =
      Finset.univ.image (fun i : ZMod k => ((true, i, 1) : Fl k)) := by
    ext ⟨s, i, j⟩
    cases s <;> fin_cases j <;> simp [label]
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
    ZMod.card]

/-- The four flags of the front passage at `i`. -/
def frontFlags (i : ZMod k) : Fin 4 → Fl k :=
  ![(false, i, 0), (true, i, 2), (true, i + 1, 0), (false, i + 1, 1)]

theorem frontFlags_injective (i : ZMod k) : Function.Injective (frontFlags k i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [frontFlags]

/-- **F — EVERY FRONT PASSAGE HOLDS FOUR FLAGS.** -/
theorem front_card (i : ZMod k) : (part (SameCycle (passage k)) (false, i, 0)).card = 4 := by
  rw [part_eq_fibre (label k) (sameCycle_iff k)]
  have : Finset.univ.filter (fun y => label k y = label k (false, i, 0)) =
      Finset.univ.image (frontFlags k i) := by
    ext ⟨s, m, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      cases s <;> fin_cases j <;> simp [label] at h
      · exact ⟨0, by simp [frontFlags, h]⟩
      · exact ⟨3, by simp [frontFlags, ← h]⟩
      · exact ⟨2, by simp [frontFlags, ← h]⟩
      · exact ⟨1, by simp [frontFlags, h]⟩
    · rintro ⟨a, ha⟩
      fin_cases a <;> simp [frontFlags] at ha <;> obtain ⟨rfl, rfl, rfl⟩ := ha <;> simp [label]
  rw [this, Finset.card_image_of_injective _ (frontFlags_injective k i), Finset.card_univ,
    Fintype.card_fin]

/-- **F — THE PASSAGE'S CHARGE IS `2·(4 − k)`.** -/
theorem charge_passage : charge (passage k) = 2 * (4 - (k : ℤ)) := by
  have hl := one_law (turn k) (cross k) (passage k) (by rw [card_fl, cyc_cross]; ring)
  have ht : charge (turn k) = 2 * k := by
    rw [RET.Convergence.TheFrontAndTheStarCountByOneLaw.charge_eq, cyc_turn, card_fl]
    push_cast; ring
  rw [counts_two, ht] at hl
  linarith

/-! ## §5 — capstone -/

/-- **F (capstone) — a line of any valence passes through a faithful layer.**

For every `k`, the doubled fan of `k` corners:
(i) has `2k` corners, `3k` crossings and `k + 2` passages, so it counts two;
(ii) has two axial passages of exactly `k` flags, one per ring;
(iii) has every front passage of four flags;
(iv) carries the passage charge `2·(4 − k)`. -/
theorem a_line_of_any_valence_passes_through_a_faithful_layer :
    cyc (turn k) = 2 * k ∧ cyc (cross k) = 3 * k ∧ cyc (passage k) = k + 2 ∧
    (cyc (turn k) : ℤ) - cyc (cross k) + cyc (passage k) = 2 ∧
    (part (SameCycle (passage k)) (false, 0, 2)).card = k ∧
    (part (SameCycle (passage k)) (true, 0, 1)).card = k ∧
    (∀ i : ZMod k, (part (SameCycle (passage k)) (false, i, 0)).card = 4) ∧
    charge (passage k) = 2 * (4 - (k : ℤ)) :=
  ⟨cyc_turn k, cyc_cross k, cyc_passage k, counts_two k, axial_false_card k, axial_true_card k,
   front_card k, charge_passage k⟩

/-! ## Axiom footprint -/

#print axioms parts_eq_card_image
#print axioms label_passage
#print axioms sameCycle_iff
#print axioms cyc_passage
#print axioms cyc_turn
#print axioms cyc_cross
#print axioms counts_two
#print axioms axial_false_card
#print axioms axial_true_card
#print axioms front_card
#print axioms charge_passage
#print axioms a_line_of_any_valence_passes_through_a_faithful_layer

end RET.Convergence.ALineOfAnyValencePassesThroughAFaithfulLayer
