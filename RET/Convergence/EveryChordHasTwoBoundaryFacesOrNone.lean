/-
Copyright (c) 2026 RET program. GPL-3.0.

# EveryChordHasTwoBoundaryFacesOrNone — a chord alternates its two legs, crossing a cell and passing
  through the gluing; a passage is the two legs composed, and reading it back through the gluing reverses
  it; so a chord holds at most two of the faces the gluing fixes, and with the parity law exactly two or
  none; each boundary face is paired with exactly one other, the other end of its chord

## §1 — two involutions, and the passage they compose

Over an arbitrary carrier, let `a` and `b` be involutions and `T := b ∘ a` the passage, `a` then `b`
(`passage`). Conjugating the passage by `b` reverses it (`b_conj_passage`), so `b (Tᵏ y) = T⁻ᵏ (b y)` for
every integer `k` (`b_passage_zpow`).

## §2 — what a chord reaches from a fixed face of `b`

From a face `x` that `b` fixes, everything the two legs reach is `Tᵏ x` or `a (Tᵏ x)` for an integer `k`
(`reach_from_a_fixed_face`).

## §3 — the fixed faces of `b` in a chord

A face `b` fixes in such a chord is `Tᵏ x` with `T²ᵏ x = x` (`fixed_face_is_a_half_passage`). If two of
them both differ from `x`, they coincide: with `m` the period of `x` under the passage, each has
`m ∣ 2k` and `m ∤ k`, so their exponents differ by a multiple of `m` (`half_period_dvd`,
`the_other_fixed_face_is_unique`). So a chord holds at most two faces `b` fixes
(`at_most_two_fixed_faces`).

## §4 — the chord law, completed

With `a` the crossing, which fixes no face, and `b` the gluing: every chord holds exactly two boundary
faces or none (`two_boundary_faces_or_none`), and each boundary face has exactly one other boundary face
in its chord (`each_boundary_face_has_one_partner`), the pairing being symmetric
(`the_partner_relation_is_symmetric`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone

/-! ## §1 — two involutions, and the passage they compose -/

section TwoInvolutions

variable {α : Type*} (a b : α → α) (ha : Function.Involutive a) (hb : Function.Involutive b)

/-- The **passage**: the leg `a`, then the leg `b`. -/
def passage : Equiv.Perm α := hb.toPerm b * ha.toPerm a

theorem passage_apply (y : α) : passage a b ha hb y = b (a y) := rfl

/-- **F — conjugating the passage by `b` reverses it.** -/
theorem b_conj_passage :
    hb.toPerm b * passage a b ha hb * (hb.toPerm b)⁻¹ = (passage a b ha hb)⁻¹ := by
  ext y
  simp only [passage, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
    Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, Equiv.Perm.mul_def,
    Equiv.trans_apply]
  rw [hb]

/-- **F — so `b (Tᵏ y) = T⁻ᵏ (b y)` for every integer `k`.** -/
theorem b_passage_zpow (k : ℤ) (y : α) :
    b ((passage a b ha hb ^ k) y) = (passage a b ha hb ^ (-k)) (b y) := by
  have h := congrArg (fun σ : Equiv.Perm α => σ (b y)) (conj_zpow (i := k) (a := hb.toPerm b)
    (b := passage a b ha hb))
  simp only at h
  rw [b_conj_passage, inv_zpow', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
  have hinv : (hb.toPerm b)⁻¹ (b y) = y := by
    rw [Equiv.Perm.inv_def, Function.Involutive.toPerm_symm, Function.Involutive.coe_toPerm, hb]
  rw [hinv, Function.Involutive.coe_toPerm] at h
  exact h.symm

/-! ## §2 — what a chord reaches from a fixed face of `b` -/

/-- One step of a chord: the leg `a` or the leg `b`. -/
def Step (x y : α) : Prop := y = a x ∨ y = b x

/-- The faces of the form `Tᵏ x` or `a (Tᵏ x)`. -/
def Reached (x y : α) : Prop :=
  ∃ k : ℤ, y = (passage a b ha hb ^ k) x ∨ y = a ((passage a b ha hb ^ k) x)

theorem passage_zpow_succ (k : ℤ) (y : α) :
    (passage a b ha hb ^ (k + 1)) y = b (a ((passage a b ha hb ^ k) y)) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, passage_apply]

/-- **F — from a face `b` fixes, the reached faces are closed under both legs.** -/
theorem reached_closed {x : α} (hx : b x = x) {y : α} (hy : Reached a b ha hb x y) :
    Reached a b ha hb x (a y) ∧ Reached a b ha hb x (b y) := by
  obtain ⟨k, rfl | rfl⟩ := hy
  · refine ⟨⟨k, Or.inr rfl⟩, ⟨-k, Or.inl ?_⟩⟩
    rw [b_passage_zpow a b ha hb, hx]
  · refine ⟨⟨k, Or.inl (ha _)⟩, ⟨k + 1, Or.inl ?_⟩⟩
    rw [passage_zpow_succ a b ha hb]

/-- **F — from a face `b` fixes, everything the two legs reach is `Tᵏ x` or `a (Tᵏ x)`.** -/
theorem reach_from_a_fixed_face {x : α} (hx : b x = x) {y : α}
    (h : Relation.EqvGen (Step a b) x y) : Reached a b ha hb x y := by
  have key : ∀ u v, Relation.EqvGen (Step a b) u v →
      (Reached a b ha hb x u ↔ Reached a b ha hb x v) := by
    intro u v huv
    induction huv with
    | rel u v hs =>
        rcases hs with rfl | rfl
        · exact ⟨fun hu => (reached_closed a b ha hb hx hu).1,
            fun hv => by have := (reached_closed a b ha hb hx hv).1; rwa [ha] at this⟩
        · exact ⟨fun hu => (reached_closed a b ha hb hx hu).2,
            fun hv => by have := (reached_closed a b ha hb hx hv).2; rwa [hb] at this⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key x y h).mp ⟨0, Or.inl (by simp)⟩

/-! ## §3 — the fixed faces of `b` in a chord -/

/-- **F — a face `b` fixes in the chord of a face `b` fixes is a half passage**: `Tᵏ x` with
`T²ᵏ x = x`. -/
theorem fixed_face_is_a_half_passage {x : α} (hx : b x = x) {y : α}
    (hy : Reached a b ha hb x y) (hby : b y = y) :
    ∃ k : ℤ, y = (passage a b ha hb ^ k) x ∧ (passage a b ha hb ^ (2 * k)) x = x := by
  have half : ∀ k : ℤ, b ((passage a b ha hb ^ k) x) = (passage a b ha hb ^ k) x →
      (passage a b ha hb ^ (2 * k)) x = x := by
    intro k hk
    rw [b_passage_zpow a b ha hb, hx] at hk
    have : (passage a b ha hb ^ (2 * k)) x =
        (passage a b ha hb ^ k) ((passage a b ha hb ^ k) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; ring_nf
    rw [this, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply]
  obtain ⟨k, rfl | rfl⟩ := hy
  · exact ⟨k, rfl, half k hby⟩
  · have hsucc : a ((passage a b ha hb ^ k) x) = (passage a b ha hb ^ (k + 1)) x :=
      ((passage_zpow_succ a b ha hb k x).trans hby).symm
    refine ⟨k + 1, hsucc, half (k + 1) ?_⟩
    rw [← hsucc]; exact hby

/-- **F — the arithmetic of a half period.** If `m` divides `2k` and `2j` but neither `k` nor `j`, it
divides `k − j`. -/
theorem half_period_dvd (m k j : ℤ) (hk : m ∣ 2 * k) (hk' : ¬ m ∣ k) (hj : m ∣ 2 * j)
    (hj' : ¬ m ∣ j) : m ∣ k - j := by
  obtain ⟨u, hu⟩ := hk
  obtain ⟨v, hv⟩ := hj
  rcases Int.even_or_odd u with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact absurd ⟨w, mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (by rw [hu, hw]; ring)⟩ hk'
  · rcases Int.even_or_odd v with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact absurd ⟨z, mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (by rw [hv, hz]; ring)⟩ hj'
    · exact ⟨w - z, mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
        (by rw [mul_sub, hu, hv, hw, hz]; ring)⟩

theorem zpow_apply_eq_self_iff (σ : Equiv.Perm α) (n : ℤ) (x : α) :
    (σ ^ n) x = x ↔ (Function.minimalPeriod (σ • ·) x : ℤ) ∣ n := by
  rw [← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd, Equiv.Perm.smul_def]

/-- **F — THE OTHER FIXED FACE IS UNIQUE.** Two faces `b` fixes in the chord of `x`, both different
from `x`, coincide. -/
theorem the_other_fixed_face_is_unique {x : α} (hx : b x = x) {y z : α}
    (hy : Reached a b ha hb x y) (hby : b y = y) (hyx : y ≠ x)
    (hz : Reached a b ha hb x z) (hbz : b z = z) (hzx : z ≠ x) : y = z := by
  obtain ⟨k, rfl, hk⟩ := fixed_face_is_a_half_passage a b ha hb hx hy hby
  obtain ⟨j, rfl, hj⟩ := fixed_face_is_a_half_passage a b ha hb hx hz hbz
  set T := passage a b ha hb
  rw [zpow_apply_eq_self_iff] at hk hj
  have hk' : ¬ (Function.minimalPeriod (T • ·) x : ℤ) ∣ k := fun h =>
    hyx ((zpow_apply_eq_self_iff T k x).mpr h)
  have hj' : ¬ (Function.minimalPeriod (T • ·) x : ℤ) ∣ j := fun h =>
    hzx ((zpow_apply_eq_self_iff T j x).mpr h)
  have hd := (zpow_apply_eq_self_iff T (k - j) x).mpr (half_period_dvd _ k j hk hk' hj hj')
  calc (T ^ k) x = (T ^ j) ((T ^ (k - j)) x) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]; ring_nf
    _ = (T ^ j) x := by rw [hd]

include ha hb in
/-- **F — A CHORD HOLDS AT MOST TWO FACES `b` FIXES.** -/
theorem at_most_two_fixed_faces [DecidableEq α] (O : Finset α)
    (hO : ∀ x ∈ O, b x = x → ∀ y ∈ O, Relation.EqvGen (Step a b) x y) :
    (O.filter (fun y => b y = y)).card ≤ 2 := by
  by_cases hne : (O.filter (fun y => b y = y)).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_filter] at hx
    by_cases hother : ∃ y ∈ O.filter (fun y => b y = y), y ≠ x
    · obtain ⟨y, hy, hyx⟩ := hother
      rw [Finset.mem_filter] at hy
      have hsub : O.filter (fun y => b y = y) ⊆ {x, y} := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hzx : z = x
        · exact Or.inl hzx
        · right
          exact the_other_fixed_face_is_unique a b ha hb hx.2
            (reach_from_a_fixed_face a b ha hb hx.2 (hO x hx.1 hx.2 z hz.1)) hz.2 hzx
            (reach_from_a_fixed_face a b ha hb hx.2 (hO x hx.1 hx.2 y hy.1)) hy.2 hyx
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · push Not at hother
      have hsub : O.filter (fun y => b y = y) ⊆ {x} := by
        intro z hz; rw [Finset.mem_singleton]; exact hother z hz
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

end TwoInvolutions

/-! ## §4 — the chord law, completed -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Face)
open RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs
  (Gluing cross cross_involutive chord mem_chord each_chord_meets_the_boundary_evenly)

variable {M : Type} [Fintype M] [DecidableEq M]

theorem step_eq (g : Gluing M) :
    RET.Convergence.TheChordsCloseOrEndOnTheBoundaryInPairs.Step g = Step cross g.glue := rfl

/-- Faces in one chord are related both ways. -/
theorem chord_related (g : Gluing M) {x y z : M × Face} (hy : y ∈ chord g x) (hz : z ∈ chord g x) :
    Relation.EqvGen (Step cross g.glue) y z := by
  rw [mem_chord, step_eq] at hy hz
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hy) hz

/-- **F — A CHORD HOLDS AT MOST TWO BOUNDARY FACES.** -/
theorem at_most_two_boundary_faces (g : Gluing M) (x : M × Face) :
    ((chord g x).filter (fun y => g.glue y = y)).card ≤ 2 :=
  at_most_two_fixed_faces cross g.glue (cross_involutive (M := M)) g.involutive (chord g x)
    (fun y hy _ z hz => chord_related g hy hz)

/-- **F — EVERY CHORD HOLDS EXACTLY TWO BOUNDARY FACES OR NONE.** -/
theorem two_boundary_faces_or_none (g : Gluing M) (x : M × Face) :
    ((chord g x).filter (fun y => g.glue y = y)).card = 0 ∨
    ((chord g x).filter (fun y => g.glue y = y)).card = 2 := by
  have h1 := at_most_two_boundary_faces g x
  obtain ⟨k, hk⟩ := each_chord_meets_the_boundary_evenly g x
  omega

/-- **F — EACH BOUNDARY FACE HAS EXACTLY ONE OTHER BOUNDARY FACE IN ITS CHORD.** -/
theorem each_boundary_face_has_one_partner (g : Gluing M) (x : M × Face) (hx : g.glue x = x) :
    ∃! y, y ∈ chord g x ∧ g.glue y = y ∧ y ≠ x := by
  have hxmem : x ∈ (chord g x).filter (fun y => g.glue y = y) :=
    Finset.mem_filter.mpr ⟨by rw [mem_chord]; exact Relation.EqvGen.refl _, hx⟩
  have hcard : ((chord g x).filter (fun y => g.glue y = y)).card = 2 := by
    rcases two_boundary_faces_or_none g x with h | h
    · rw [Finset.card_eq_zero] at h; rw [h] at hxmem; simp at hxmem
    · exact h
  obtain ⟨u, v, huv, hfe⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ y, (y ∈ chord g x ∧ g.glue y = y) ↔ (y = u ∨ y = v) := by
    intro y
    have := Finset.ext_iff.mp hfe y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hx' := (hmem x).mp ⟨(Finset.mem_filter.mp hxmem).1, hx⟩
  rcases hx' with rfl | rfl
  · refine ⟨v, ⟨((hmem v).mpr (Or.inr rfl)).1, ((hmem v).mpr (Or.inr rfl)).2, huv.symm⟩, ?_⟩
    rintro y ⟨hy1, hy2, hy3⟩
    rcases (hmem y).mp ⟨hy1, hy2⟩ with rfl | rfl
    · exact absurd rfl hy3
    · rfl
  · refine ⟨u, ⟨((hmem u).mpr (Or.inl rfl)).1, ((hmem u).mpr (Or.inl rfl)).2, huv⟩, ?_⟩
    rintro y ⟨hy1, hy2, hy3⟩
    rcases (hmem y).mp ⟨hy1, hy2⟩ with rfl | rfl
    · rfl
    · exact absurd rfl hy3

/-- **F — the partner relation is symmetric**: if `y` is in `x`'s chord, `x` is in `y`'s. -/
theorem the_partner_relation_is_symmetric (g : Gluing M) {x y : M × Face} (h : y ∈ chord g x) :
    x ∈ chord g y := by
  rw [mem_chord] at *
  exact Relation.EqvGen.symm _ _ h

/-! ## §5 — capstone -/

/-- **F (capstone) — every chord has two boundary faces or none.**

(i) Over any carrier, for involutions `a`, `b` and the passage `T = b ∘ a`: conjugating `T` by `b`
reverses it; from a face `b` fixes, everything reached is `Tᵏ x` or `a (Tᵏ x)`; a face `b` fixes there is
a half passage; and two such faces, both other than `x`, coincide.
(ii) For a mesh — the crossing and a gluing — every chord holds at most two boundary faces, hence, with
the parity law, exactly two or none.
(iii) Each boundary face has exactly one other boundary face in its chord, and the relation is
symmetric. -/
theorem every_chord_has_two_boundary_faces_or_none :
    (∀ (N : Type) [Fintype N] [DecidableEq N] (g : Gluing N) (x : N × Face),
      ((chord g x).filter (fun y => g.glue y = y)).card = 0 ∨
      ((chord g x).filter (fun y => g.glue y = y)).card = 2) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (g : Gluing N) (x : N × Face), g.glue x = x →
      ∃! y, y ∈ chord g x ∧ g.glue y = y ∧ y ≠ x) :=
  ⟨fun N _ _ g x => two_boundary_faces_or_none g x,
   fun N _ _ g x hx => each_boundary_face_has_one_partner g x hx⟩

/-! ## Axiom footprint -/

#print axioms b_conj_passage
#print axioms b_passage_zpow
#print axioms reach_from_a_fixed_face
#print axioms fixed_face_is_a_half_passage
#print axioms half_period_dvd
#print axioms the_other_fixed_face_is_unique
#print axioms at_most_two_fixed_faces
#print axioms at_most_two_boundary_faces
#print axioms two_boundary_faces_or_none
#print axioms each_boundary_face_has_one_partner
#print axioms every_chord_has_two_boundary_faces_or_none

end RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone
