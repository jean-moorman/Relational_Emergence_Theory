/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope:
  the limit-only scope on the tower it belongs to — no rung determines the content, the whole family
  does, and the content that is limit-only is exactly the content no finite accumulation reaches

A precision scope is a statement about **determination**: what a reading fixes and what it leaves
open. The three aspects then differ in one vocabulary — the discrete reading fails to determine at a
single stage, a finite composite determines exactly, and here no finite stage determines while the
whole family does.

**The modulus is the trinary's own cardinality.** `base = Fintype.card TrinaryLeg`, and
`three_trinary_legs` decides it to be `3` (`base_eq_three`). Nothing about the modulus is written
down; a positional register counts which aspect content occupies, and that count is the modulus.

**A tower element is a reading at every rung, each refining the one below.** `TowerElement` carries
`view : ℕ → ℤ`, bounded by its rung's modulus and agreeing with the next rung's reading modulo its
own. That is the tower, and it is the only structure here.

**No rung determines.** For every rung `k` there are two distinct tower elements whose readings at
`k` agree (`no_rung_determines`) — so a reading at any single finite rung leaves the content open, at
every rung and by the same shape at each.

**The whole family determines.** Two tower elements agreeing at every rung are equal
(`all_rungs_determine`). So the content is carried by the family of readings and by no member of it.
Those two together are the limit-only scope, stated on determination rather than on an inequality
between a chosen series and a chosen sum.

**And the scope is not vacuous: it separates finite accumulations from the rest.** Every
non-negative integer accumulation is returned exactly by some rung (`finite_content_is_pinned`) — the
finite case is pinned, which is the bridge's scope. The element whose every digit is maximal is a
tower element that no accumulation reaches (`maximal_is_not_finite`). So the content that is
limit-only is exactly the content that is not any finite accumulation, and it exists.
-/

import RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope

open RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry (TrinaryLeg three_trinary_legs)

/-! ## §1 — the modulus is the trinary's cardinality -/

/-- The **modulus**: a positional register counts which aspect content occupies, so the modulus is
the number of aspects. It is not a numeral written here. -/
def base : ℕ := Fintype.card TrinaryLeg

theorem base_eq_three : base = 3 := three_trinary_legs

theorem base_pos : 0 < base := by rw [base_eq_three]; norm_num

theorem one_lt_base : 1 < base := by rw [base_eq_three]; norm_num

/-- The modulus as an integer. -/
def B : ℤ := (base : ℤ)

theorem B_eq : B = 3 := by unfold B; rw [base_eq_three]; norm_num

theorem B_pow_pos (k : ℕ) : (0 : ℤ) < B ^ k := by
  apply pow_pos; rw [B_eq]; norm_num

theorem B_pow_ne (k : ℕ) : B ^ k ≠ 0 := ne_of_gt (B_pow_pos k)

/-- Each rung's modulus divides the next. -/
theorem B_pow_dvd_succ (k : ℕ) : B ^ k ∣ B ^ (k + 1) := pow_dvd_pow B (by omega)

/-! ## §2 — a tower element -/

/-- A **tower element**: a reading at every rung, bounded by that rung's modulus, and refining — the
rung-`k` reading is the rung-`(k+1)` reading seen at rung `k`. This is the tower and nothing else. -/
@[ext]
structure TowerElement where
  /-- The reading at each rung. -/
  view : ℕ → ℤ
  /-- Each reading is non-negative. -/
  nonneg : ∀ k, 0 ≤ view k
  /-- Each reading is below its rung's modulus. -/
  bounded : ∀ k, view k < B ^ k
  /-- Each reading is the next rung's reading seen at this rung. -/
  refines : ∀ k, view k = view (k + 1) % B ^ k

/-- **F — the bottom rung reads nothing.** Rung `0` has modulus `1`, so its reading is `0` for every
tower element: the tower begins with no content distinguished, which is what a rung-`0` view is. -/
theorem view_zero (x : TowerElement) : x.view 0 = 0 := by
  have h0 := x.nonneg 0
  have h1 := x.bounded 0
  simp only [pow_zero] at h1
  omega

/-! ## §3 — the tower element determined by a finite accumulation -/

/-- The tower element of a **finite accumulation**: its rung-`k` reading is the accumulation seen at
rung `k`. -/
def ofInt (n : ℤ) : TowerElement where
  view := fun k => n % B ^ k
  nonneg := fun k => Int.emod_nonneg n (B_pow_ne k)
  bounded := fun k => Int.emod_lt_of_pos n (B_pow_pos k)
  refines := fun k => (Int.emod_emod_of_dvd n (B_pow_dvd_succ k)).symm

theorem ofInt_view (n : ℤ) (k : ℕ) : (ofInt n).view k = n % B ^ k := rfl

/-! ## §4 — no rung determines -/

/-- **F — at every rung there are two distinct tower elements with the same reading.** The witnesses
are the empty accumulation and one of exactly that rung's modulus, which reads as `0` there and is
visible one rung further up. So a reading at any single finite rung leaves the content open — at
every rung, and by the same shape at each. -/
theorem no_rung_determines (k : ℕ) :
    ∃ x y : TowerElement, x ≠ y ∧ x.view k = y.view k := by
  refine ⟨ofInt 0, ofInt (B ^ k), ?_, ?_⟩
  · intro h
    have hk1 : (ofInt 0).view (k + 1) = (ofInt (B ^ k)).view (k + 1) := by rw [h]
    rw [ofInt_view, ofInt_view, Int.zero_emod] at hk1
    have hlt : B ^ k < B ^ (k + 1) := by
      have hp := B_pow_pos k
      have hsucc : B ^ (k + 1) = B ^ k * B := by ring
      rw [hsucc, B_eq] at *
      nlinarith
    rw [Int.emod_eq_of_lt (le_of_lt (B_pow_pos k)) hlt] at hk1
    exact (ne_of_lt (B_pow_pos k)) hk1
  · rw [ofInt_view, ofInt_view, Int.zero_emod, Int.emod_self]

/-! ## §5 — the whole family determines -/

/-- **F — two tower elements agreeing at every rung are equal.** The content is carried by the
family of readings and by no member of it: with `no_rung_determines`, this is the limit-only scope. -/
theorem all_rungs_determine (x y : TowerElement) (h : ∀ k, x.view k = y.view k) : x = y := by
  ext k
  exact h k

/-! ## §6 — the scope is not vacuous: finite accumulations are pinned, and something is not one -/

/-- **F — a helper, elementary.** -/
theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    have h1 : 0 < 3 ^ m := pow_pos (by norm_num) m
    have h2 : (3 : ℕ) ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
    omega

/-- **F — every non-negative integer is below some rung's modulus.** -/
theorem lt_some_modulus (n : ℤ) (hn : 0 ≤ n) : ∃ k : ℕ, n < B ^ k := by
  refine ⟨n.toNat, ?_⟩
  have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
  have h2 : n.toNat < 3 ^ n.toNat := nat_lt_three_pow n.toNat
  have h3 : B ^ n.toNat = ((3 ^ n.toNat : ℕ) : ℤ) := by rw [B_eq]; push_cast; ring
  omega

/-- **F — a finite accumulation is returned exactly by some rung.** This is the contrast that makes
the scope a distinction rather than a description: finite content is pinned at a finite stage, which
is the bridge's scope, and it is what limit-only content is not. -/
theorem finite_content_is_pinned (n : ℤ) (hn : 0 ≤ n) : ∃ k : ℕ, (ofInt n).view k = n := by
  obtain ⟨k, hk⟩ := lt_some_modulus n hn
  exact ⟨k, by rw [ofInt_view, Int.emod_eq_of_lt hn hk]⟩

/-- The tower element whose reading at every rung is maximal. -/
def maximal : TowerElement where
  view := fun k => B ^ k - 1
  nonneg := fun k => by
    have := B_pow_pos k
    have hone : (1 : ℤ) ≤ B ^ k := by
      have h1 : B ^ k = ((3 ^ k : ℕ) : ℤ) := by rw [B_eq]; push_cast; ring
      have h2 : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
      omega
    omega
  bounded := fun k => by omega
  refines := fun k => by
    have hsucc : B ^ (k + 1) - 1 = (B ^ k - 1) + B ^ k * (B - 1) := by ring
    have hone : (1 : ℤ) ≤ B ^ k := by
      have h1 : B ^ k = ((3 ^ k : ℕ) : ℤ) := by rw [B_eq]; push_cast; ring
      have h2 : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
      omega
    rw [hsucc, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]

theorem maximal_view (k : ℕ) : maximal.view k = B ^ k - 1 := rfl

/-- **F — the maximal element is not any finite accumulation.** No non-negative integer's tower
element is it: a single accumulation would have to equal `B ^ k − 1` at two consecutive rungs at
once. So the limit-only scope has content in it, and that content is exactly what no finite stage
reaches. -/
theorem maximal_is_not_finite (n : ℤ) (hn : 0 ≤ n) : ofInt n ≠ maximal := by
  intro h
  obtain ⟨k, hk⟩ := lt_some_modulus n hn
  have hk1 : n < B ^ (k + 1) := by
    have hp := B_pow_pos k
    have hsucc : B ^ (k + 1) = B ^ k * B := by ring
    rw [hsucc, B_eq] at *
    nlinarith
  have e0 : (ofInt n).view k = maximal.view k := by rw [h]
  have e1 : (ofInt n).view (k + 1) = maximal.view (k + 1) := by rw [h]
  rw [ofInt_view, maximal_view, Int.emod_eq_of_lt hn hk] at e0
  rw [ofInt_view, maximal_view, Int.emod_eq_of_lt hn hk1] at e1
  have hsucc : B ^ (k + 1) = B ^ k * B := by ring
  rw [hsucc, B_eq] at e1
  rw [B_eq] at e0
  omega

/-! ## §7 — capstone -/

/-- **F (capstone) — the limit-only scope, on the tower.**
(i) The modulus is the trinary's own cardinality.
(ii) No finite rung determines the content: at every rung two distinct tower elements read alike.
(iii) The whole family of rung readings does determine it.
(iv) The scope is a distinction and not a description: every finite accumulation is pinned at some
rung, and there is a tower element that is no finite accumulation. -/
theorem tower_limit_only_scope :
    base = 3 ∧
    (∀ k : ℕ, ∃ x y : TowerElement, x ≠ y ∧ x.view k = y.view k) ∧
    (∀ x y : TowerElement, (∀ k, x.view k = y.view k) → x = y) ∧
    (∀ n : ℤ, 0 ≤ n → ∃ k : ℕ, (ofInt n).view k = n) ∧
    (∀ n : ℤ, 0 ≤ n → ofInt n ≠ maximal) :=
  ⟨base_eq_three, no_rung_determines, all_rungs_determine,
   finite_content_is_pinned, maximal_is_not_finite⟩

/-! ## Axiom footprint -/

#print axioms base_eq_three
#print axioms view_zero
#print axioms no_rung_determines
#print axioms all_rungs_determine
#print axioms finite_content_is_pinned
#print axioms maximal_is_not_finite
#print axioms tower_limit_only_scope

end RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope
