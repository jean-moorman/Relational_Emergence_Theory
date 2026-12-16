/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheValenceIsThePassagesPeriod — for two involutions on a finite carrier, the first fixing nothing, the
  passage (the first, then the second) returns every point; what the two reach from a point is its
  passage orbit and that orbit's image under the first; the two halves meet only where the second fixes a
  point of the cycle; so a cycle the second fixes nowhere has twice the passage's period; an edge cycle
  with no boundary flag has valence the passage's period, and the regular block's edges have valence four

## §1 — the passage returns

For involutions `a`, `b` the passage is `pass a b y = b (a y)` (`pass`). On a finite carrier every point
returns under it (`pass_returns`): its period is positive. Reading the passage back through the first
involution reverses it, `pass (a (passᵏ z)) … = a z` (`back_through_the_first`).

## §2 — what the two reach

From any point, the two involutions reach exactly the points `passᵏ x` and `a (passᵏ x)`
(`reach_iff`). The second involution sends `passᵏ x` to `a (pass^(k + m − 1) x)`, with `m` the period, and
`a (passᵏ x)` to `pass^(k+1) x` (`b_on_the_orbit`, `b_on_the_image`).

## §3 — the halves meet only at a fixed point

If `passʲ x = a (passᵏ x)`, then either the first involution or the second fixes a point the two reach
(`a_meeting_is_a_fixed_point`). So when the first fixes nothing and the second fixes nothing the two reach,
the reached points number twice the period (`card_reach`).

## §4 — the valence

For a mesh gluing, an edge cycle in which no flag is on a boundary face holds twice the passage's period in
flags (`closed_cycle_card`), so its valence is that period (`valence_is_the_period`). In the regular block
every flag at the shared corner lies on no boundary face along its cycle, and its passage period is four
(`regular_period_is_four`), so its valence is four (`regular_valence_is_four`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheValenceIsThePassagesPeriod

open Function
open RET.Convergence.EveryChordHasTwoBoundaryFacesOrNone (Step)

/-! ## §1 — the passage returns -/

section TwoInvolutions

variable {α : Type*} [Finite α] (a b : α → α)

/-- The **passage**: the first involution, then the second. -/
def pass (y : α) : α := b (a y)

variable {a b} (ha : Involutive a) (hb : Involutive b)
include ha hb

theorem pass_injective : Injective (pass a b) := fun y z h => ha.injective (hb.injective h)

/-- **F — the second involution is the passage after the first.** -/
theorem b_eq_pass_a (w : α) : b w = pass a b (a w) := by simp [pass, ha w]

/-- **F — reading the passage back through the first involution reverses one step.** -/
theorem pass_a_pass (z : α) : pass a b (a (pass a b z)) = a z := by
  show b (a (a (b (a z)))) = a z
  rw [ha (b (a z)), hb (a z)]

/-- **F — and `k` steps.** -/
theorem back_through_the_first (n : ℕ) (z : α) :
    (pass a b)^[n] (a ((pass a b)^[n] z)) = a z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply' (pass a b) n z, iterate_succ_apply, pass_a_pass ha hb, ih]

/-- **F — every point returns under the passage**: its period is positive. -/
theorem pass_returns (x : α) : 0 < minimalPeriod (pass a b) x := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (pass a b)^[n] x)
  have key : ∀ i j : ℕ, i < j → (pass a b)^[i] x = (pass a b)^[j] x →
      0 < minimalPeriod (pass a b) x := by
    intro i j hlt he
    apply minimalPeriod_pos_of_mem_periodicPts
    refine ⟨j - i, by omega, ?_⟩
    have hj : (pass a b)^[j] x = (pass a b)^[i] ((pass a b)^[j - i] x) := by
      rw [← iterate_add_apply]; congr 1; omega
    rw [hj] at he
    exact ((pass_injective ha hb).iterate i he).symm
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt h
  · exact key j i hlt h.symm

/-! ## §2 — what the two reach -/

/-- The points `passᵏ x` and `a (passᵏ x)`. -/
def Reach (x y : α) : Prop := ∃ k : ℕ, y = (pass a b)^[k] x ∨ y = a ((pass a b)^[k] x)

/-- **F — the second involution on the orbit.** -/
theorem b_on_the_orbit (x : α) (k : ℕ) :
    b ((pass a b)^[k] x) = a ((pass a b)^[k + minimalPeriod (pass a b) x - 1] x) := by
  have hm := pass_returns ha hb x
  set m := minimalPeriod (pass a b) x
  have hper : (pass a b)^[k] x = (pass a b)^[k + m] x := (iterate_add_minimalPeriod_eq).symm
  have hsucc : (pass a b)^[k + m] x = pass a b ((pass a b)^[k + m - 1] x) := by
    rw [← iterate_succ_apply' (pass a b)]; congr 1; omega
  rw [b_eq_pass_a ha hb, hper, hsucc, pass_a_pass ha hb]

/-- **F — the second involution on the image.** -/
theorem b_on_the_image (x : α) (k : ℕ) :
    b (a ((pass a b)^[k] x)) = (pass a b)^[k + 1] x := by
  rw [iterate_succ_apply']; rfl

theorem reach_closed (x : α) {y : α} (hy : Reach (a := a) (b := b) x y) :
    Reach (a := a) (b := b) x (a y) ∧ Reach (a := a) (b := b) x (b y) := by
  obtain ⟨k, rfl | rfl⟩ := hy
  · exact ⟨⟨k, Or.inr rfl⟩, ⟨_, Or.inr (b_on_the_orbit ha hb x k)⟩⟩
  · exact ⟨⟨k, Or.inl (ha _)⟩, ⟨k + 1, Or.inl (b_on_the_image ha hb x k)⟩⟩

/-- **F — WHAT THE TWO REACH.** -/
theorem reach_iff (x y : α) :
    Relation.EqvGen (Step a b) x y ↔ Reach (a := a) (b := b) x y := by
  constructor
  · intro h
    have key : ∀ u v, Relation.EqvGen (Step a b) u v →
        (Reach (a := a) (b := b) x u ↔ Reach (a := a) (b := b) x v) := by
      intro u v huv
      induction huv with
      | rel u v hs =>
          rcases hs with rfl | rfl
          · exact ⟨fun hu => (reach_closed ha hb x hu).1,
              fun hv => by have := (reach_closed ha hb x hv).1; rwa [ha] at this⟩
          · exact ⟨fun hu => (reach_closed ha hb x hu).2,
              fun hv => by have := (reach_closed ha hb x hv).2; rwa [hb] at this⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key x y h).mp ⟨0, Or.inl rfl⟩
  · rintro ⟨k, rfl | rfl⟩
    · induction k with
      | zero => exact Relation.EqvGen.refl _
      | succ k ih =>
          refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inr ?_)))
          rw [iterate_succ_apply']; rfl
    · have hk : Relation.EqvGen (Step a b) x ((pass a b)^[k] x) := by
        induction k with
        | zero => exact Relation.EqvGen.refl _
        | succ k ih =>
            refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inr ?_)))
            rw [iterate_succ_apply']; rfl
      exact Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-! ## §3 — the halves meet only at a fixed point -/

/-- **F — WHERE THE HALVES MEET, ONE OF THE INVOLUTIONS FIXES A POINT THE TWO REACH.** -/
theorem a_meeting_is_a_fixed_point (x : α) (j k : ℕ)
    (h : (pass a b)^[j] x = a ((pass a b)^[k] x)) :
    ∃ w, Reach (a := a) (b := b) x w ∧ (a w = w ∨ b w = w) := by
  have hm := pass_returns ha hb x
  set m := minimalPeriod (pass a b) x
  set y := (pass a b)^[k] x
  have hd : ∀ d, d = j + m * k - k → (pass a b)^[d] y = a y := by
    intro d hdd
    rw [← h]
    have hy : (pass a b)^[d] y = (pass a b)^[j + m * k] x := by
      rw [← iterate_add_apply]; congr 1; have : k ≤ m * k := Nat.le_mul_of_pos_left k hm; omega
    rw [hy, iterate_add_apply, ((isPeriodicPt_minimalPeriod (pass a b) x).mul_const k).eq]
  obtain ⟨e, he | he⟩ := Nat.even_or_odd' (j + m * k - k)
  · have hd2 : (pass a b)^[2 * e] y = a y := hd (2 * e) he.symm
    refine ⟨(pass a b)^[e] y, ⟨e + k, Or.inl ?_⟩, Or.inl ?_⟩
    · rw [iterate_add_apply (pass a b) e k x]
    · apply (pass_injective ha hb).iterate e
      rw [back_through_the_first ha hb, ← hd2, two_mul, iterate_add_apply]
  · have hd2 : (pass a b)^[2 * e + 1] y = a y := hd (2 * e + 1) he.symm
    refine ⟨(pass a b)^[e + 1] y, ⟨e + 1 + k, Or.inl ?_⟩, Or.inr ?_⟩
    · rw [iterate_add_apply (pass a b) (e + 1) k x]
    · have hw : a ((pass a b)^[e + 1] y) = (pass a b)^[e] y := by
        apply (pass_injective ha hb).iterate (e + 1)
        rw [back_through_the_first ha hb, ← hd2, show 2 * e + 1 = (e + 1) + e by omega,
          iterate_add_apply]
      rw [b_eq_pass_a ha hb, hw, ← iterate_succ_apply' (pass a b)]

omit [Finite α] in
theorem card_iterates [Fintype α] [DecidableEq α] (x : α) (m : ℕ)
    (hm : m = minimalPeriod (pass a b) x) :
    ((Finset.range m).image (fun k => (pass a b)^[k] x)).card = m := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [hm] at hi hj
  exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

omit [Finite α] in
open scoped Classical in
/-- **F — THE REACHED POINTS NUMBER TWICE THE PERIOD**, when the first involution fixes nothing and the
second fixes nothing reached. -/
theorem card_reach [Fintype α] [DecidableEq α] (x : α) (ha0 : ∀ y, a y ≠ y)
    (hb0 : ∀ y, Reach (a := a) (b := b) x y → b y ≠ y) :
    (Finset.univ.filter (fun y => Relation.EqvGen (Step a b) x y)).card =
      2 * minimalPeriod (pass a b) x := by
  classical
  have hm := pass_returns ha hb x
  set m := minimalPeriod (pass a b) x with hmdef
  set A := (Finset.range m).image (fun k => (pass a b)^[k] x)
  have hA : A.card = m := card_iterates ha hb x m hmdef
  have hAa : (A.image a).card = m := by rw [Finset.card_image_of_injective _ ha.injective, hA]
  have hset : Finset.univ.filter (fun y => Relation.EqvGen (Step a b) x y) = A ∪ A.image a := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reach_iff ha hb, Finset.mem_union,
      Finset.mem_image, Finset.mem_range, A]
    constructor
    · rintro ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k % m, Nat.mod_lt _ hm, iterate_mod_minimalPeriod_eq⟩
      · exact Or.inr ⟨_, ⟨k % m, Nat.mod_lt _ hm, rfl⟩, by rw [iterate_mod_minimalPeriod_eq]⟩
    · rintro (⟨k, -, rfl⟩ | ⟨_, ⟨k, -, rfl⟩, rfl⟩)
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨k, Or.inr rfl⟩
  have hdisj : Disjoint A (A.image a) := by
    rw [Finset.disjoint_left]
    rintro y hy hy'
    simp only [A, Finset.mem_image, Finset.mem_range] at hy hy'
    obtain ⟨j, -, rfl⟩ := hy
    obtain ⟨_, ⟨k, -, rfl⟩, hk⟩ := hy'
    obtain ⟨w, hw, hfix | hfix⟩ := a_meeting_is_a_fixed_point ha hb x j k hk.symm
    · exact ha0 w hfix
    · exact hb0 w hw hfix
  rw [hset, Finset.card_union_of_disjoint hdisj, hA, hAa]; ring

end TwoInvolutions

/-! ## §4 — the valence -/

open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary

variable {M : Type} [Fintype M] [DecidableEq M]

open scoped Classical in
/-- **F — A CYCLE WITH NO BOUNDARY FLAG HOLDS TWICE THE PASSAGE'S PERIOD.** -/
theorem closed_cycle_card (G : MeshGluing M) (p : M × Flag)
    (hclosed : ∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) :
    (edgeCycle G p).card = 2 * minimalPeriod (pass sEdgeM (glueFlag G)) p := by
  classical
  have h := card_reach sEdgeM_involutive (glueFlag_involutive G) p sEdgeM_no_fixed
    (fun y hy => hclosed y ((mem_edgeCycle G p y).mpr
      ((reach_iff sEdgeM_involutive (glueFlag_involutive G) p y).mpr hy)))
  have hset : edgeCycle G p =
      Finset.univ.filter (fun y => Relation.EqvGen (Step sEdgeM (glueFlag G)) p y) := by
    ext q; rw [mem_edgeCycle]; simp
  rw [hset]; exact h

/-- **F — SO ITS VALENCE IS THE PASSAGE'S PERIOD.** -/
theorem valence_is_the_period (G : MeshGluing M) (p : M × Flag)
    (hclosed : ∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) :
    valence G p = minimalPeriod (pass sEdgeM (glueFlag G)) p := by
  unfold valence
  rw [closed_cycle_card G p hclosed]
  omega

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)

theorem regular_pass : pass sEdgeM (glueFlag regular) = regularPassage := by
  funext p; exact regularFlag_eq (sEdgeM p)

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- **F — along the cycle of a flag at the shared corner no flag is on a boundary face.** -/
theorem regular_cycle_has_no_boundary : ∀ (T : Sub) (en : EN), ∀ k ∈ [0, 1, 2, 3],
    regularFlag (regularPassage^[k] (T, (Tᶜ, en))) ≠ regularPassage^[k] (T, (Tᶜ, en)) ∧
    regularFlag (sEdgeM (regularPassage^[k] (T, (Tᶜ, en)))) ≠
      sEdgeM (regularPassage^[k] (T, (Tᶜ, en))) := by
  decide +kernel

/-- **F — THE REGULAR PASSAGE AT THE SHARED CORNER HAS PERIOD FOUR.** -/
theorem regular_period_is_four (T : Sub) (en : EN) :
    minimalPeriod regularPassage (T, (Tᶜ, en)) = 4 := by
  obtain ⟨h4, h2, -⟩ := regular_passage_has_period_four T en
  have hper : IsPeriodicPt regularPassage 4 (T, (Tᶜ, en)) := h4
  have hdvd := hper.minimalPeriod_dvd
  have hpos := hper.minimalPeriod_pos (by norm_num)
  have hle : minimalPeriod regularPassage (T, (Tᶜ, en)) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have h2' : ¬ IsPeriodicPt regularPassage 2 (T, (Tᶜ, en)) := h2
  interval_cases h : minimalPeriod regularPassage (T, (Tᶜ, en))
  · have := (isPeriodicPt_minimalPeriod regularPassage (T, (Tᶜ, en))).mul_const 2
    rw [h] at this; exact absurd (by simpa using this) h2'
  · have := isPeriodicPt_minimalPeriod regularPassage (T, (Tᶜ, en))
    rw [h] at this; exact absurd this h2'
  · exact absurd hdvd (by decide)
  · rfl

/-- **F — THE REGULAR BLOCK'S EDGES AT THE SHARED CORNER HAVE VALENCE FOUR.** -/
theorem regular_valence_is_four (T : Sub) (en : EN) : valence regular (T, (Tᶜ, en)) = 4 := by
  rw [valence_is_the_period, regular_pass, regular_period_is_four]
  intro q hq
  rw [mem_edgeCycle, reach_iff sEdgeM_involutive (glueFlag_involutive regular)] at hq
  obtain ⟨k, rfl | rfl⟩ := hq <;> rw [regular_pass]
  · rw [← iterate_mod_minimalPeriod_eq, regular_period_is_four, regularFlag_eq]
    have hk : k % 4 ∈ [0, 1, 2, 3] := by
      have := Nat.mod_lt k (by norm_num : 0 < 4); interval_cases k % 4 <;> decide
    exact (regular_cycle_has_no_boundary T en (k % 4) hk).1
  · rw [← iterate_mod_minimalPeriod_eq, regular_period_is_four, regularFlag_eq]
    have hk : k % 4 ∈ [0, 1, 2, 3] := by
      have := Nat.mod_lt k (by norm_num : 0 < 4); interval_cases k % 4 <;> decide
    exact (regular_cycle_has_no_boundary T en (k % 4) hk).2

/-! ## §5 — capstone -/

/-- **F (capstone) — the valence is the passage's period.**

(i) For involutions on a finite carrier, every point returns under the passage, and the two reach exactly
the passage orbit and its image under the first; the halves meet only where an involution fixes a point
reached; so with the first fixing nothing and the second fixing nothing reached, the reached points number
twice the period.
(ii) An edge cycle with no boundary flag holds twice the passage's period, so its valence is that period.
(iii) The regular block's edges at the shared corner have valence four. -/
theorem the_valence_is_the_passages_period :
    (∀ (G : MeshGluing M) (p : M × Flag), (∀ q ∈ edgeCycle G p, glueFlag G q ≠ q) →
      valence G p = minimalPeriod (pass sEdgeM (glueFlag G)) p) ∧
    (∀ (T : Sub) (en : EN), valence regular (T, (Tᶜ, en)) = 4) :=
  ⟨valence_is_the_period, regular_valence_is_four⟩

/-! ## Axiom footprint -/

#print axioms pass_returns
#print axioms back_through_the_first
#print axioms reach_iff
#print axioms a_meeting_is_a_fixed_point
#print axioms card_reach
#print axioms closed_cycle_card
#print axioms valence_is_the_period
#print axioms regular_period_is_four
#print axioms regular_valence_is_four
#print axioms the_valence_is_the_passages_period

end RET.Convergence.TheValenceIsThePassagesPeriod
