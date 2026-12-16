/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheProductReadsTheBody — each position carries the binary on the pair `(v, u·v)`; the depth-2 product
  splits the ordered pairs of distinct positions into the two orientations; the positive reading is the
  twelve-point body, the negative reading is its reversal, and reading both — no orientation
  privileged — gives one body exactly at equilibrium

## §1 — the orientation, from the product

For positions `u ≠ v` among `iH, jH, kH`, the product `u·v` is plus or minus the third position. The
ordered pairs with `u·v` a position are exactly `posPairs`, those with `u·v` the negative of a position
exactly `negPairs` (`the_orientation_is_read_from_the_product`); the two lists are disjoint and together
are exactly the ordered pairs of distinct positions (`the_orientations_partition_the_pairs`).

## §2 — the reading of a pair

`castQ` carries a depth-2 element over `ℤ` to the same element over `ℝ`, and carries products to products
(`castQ_mul`). The **reading** of a pair `(u, v)` at `t` is the set of points
`s₁·v + (s₂·t)·(u·v)` with `s₁, s₂ ∈ {1, −1}`; the reading of a list of pairs is the union of its pairs'
readings.

## §3 — the two readings

The positive reading is `body t` (`the_positive_reading_is_the_body`). The negative reading is the image of
`body t` under the lift of the reversal, `swapIJ` (`the_negative_reading_is_the_reversed_body`). For
`t > 0` the two readings are equal exactly when `t = 1` (`the_readings_coincide_iff`), and the reading of
both orientations together is `body t` exactly when `Equilibrium t`
(`the_unprivileged_reading_is_the_body_iff_equilibrium`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReversalLiftsToTheBridgeProduct
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheProductReadsTheBody

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.ThePositionsAreTheAnticommutingUnits
  (kH pureQ pureQ_congr body scaleQ conjR conjZ conj_CD)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct
  (swapIJ swapIJ_pureQ swapIJ_involutive swapIJ_preserves_the_body_iff kH_eq)

/-! ## §1 — the orientation, from the product -/

/-- The three positions' units. -/
def units : List HH := [iH, jH, kH]

/-- The ordered pairs of positions whose product is a position. -/
def posPairs : List (HH × HH) := [(iH, jH), (jH, kH), (kH, iH)]

/-- The ordered pairs of positions whose product is the negative of a position. -/
def negPairs : List (HH × HH) := [(iH, kH), (jH, iH), (kH, jH)]

/-- **F — THE ORIENTATION IS READ FROM THE PRODUCT.** For positions `u, v`, the product is a position
exactly on `posPairs` and the negative of a position exactly on `negPairs`. -/
theorem the_orientation_is_read_from_the_product :
    ∀ u ∈ units, ∀ v ∈ units,
      ((∃ w ∈ units, u * v = w) ↔ (u, v) ∈ posPairs) ∧
      ((∃ w ∈ units, u * v = -w) ↔ (u, v) ∈ negPairs) := by
  decide

/-- **F — the two orientations partition the ordered pairs of distinct positions.** -/
theorem the_orientations_partition_the_pairs :
    ∀ u ∈ units, ∀ v ∈ units,
      (u ≠ v ↔ ((u, v) ∈ posPairs ∨ (u, v) ∈ negPairs)) ∧
      ¬ ((u, v) ∈ posPairs ∧ (u, v) ∈ negPairs) := by
  intro u hu v hv
  simp only [units, List.mem_cons, List.mem_nil_iff, or_false] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- **F — the negative orientation is the positive one with each pair reversed.** -/
theorem negPairs_are_posPairs_reversed : negPairs = [(iH, kH), (jH, iH), (kH, jH)] ∧
    posPairs.map Prod.swap = [(jH, iH), (kH, jH), (iH, kH)] := ⟨rfl, rfl⟩

/-! ## §2 — the reading of a pair -/

/-- A depth-2 element over `ℤ`, read over `ℝ`. -/
def castQ (x : HH) : CD (CD ℝ) := ⟨⟨(x.re.re : ℝ), (x.re.im : ℝ)⟩, ⟨(x.im.re : ℝ), (x.im.im : ℝ)⟩⟩

/-- **F — reading over `ℝ` carries products to products.** -/
theorem castQ_mul (x y : HH) : castQ (x * y) = castQ x * castQ y := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;>
    simp only [castQ, re_mul, im_mul, conj_CD, conjR, conjZ, sub_eq_add_neg, re_neg, im_neg,
      re_add, im_add] <;> push_cast <;> ring

/-- The **reading of a pair** `(u, v)` at `t`: the points `s₁·v + (s₂·t)·(u·v)`. -/
def readingAt (t : ℝ) (p : HH × HH) : Set (CD (CD ℝ)) :=
  {x | ∃ s₁ s₂ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
    x = scaleQ s₁ (castQ p.2) + scaleQ (s₂ * t) (castQ (p.1 * p.2))}

/-- The **reading of a list of pairs**: the union of the pairs' readings. -/
def reading (L : List (HH × HH)) (t : ℝ) : Set (CD (CD ℝ)) := {x | ∃ p ∈ L, x ∈ readingAt t p}

theorem reading_append (L M : List (HH × HH)) (t : ℝ) :
    reading (L ++ M) t = reading L t ∪ reading M t := by
  ext x
  simp only [reading, Set.mem_setOf_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, hx⟩
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨p, hp, hx⟩
  · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
    · exact ⟨p, Or.inl hp, hx⟩
    · exact ⟨p, Or.inr hp, hx⟩

theorem scale_add_pureQ (s r a b c a' b' c' : ℝ) :
    scaleQ s (pureQ a b c) + scaleQ r (pureQ a' b' c')
      = pureQ (s * a + r * a') (s * b + r * b') (s * c + r * c') := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [scaleQ, pureQ]

theorem castQ_iH : castQ iH = pureQ 1 0 0 := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [castQ, pureQ, iH, iC]

theorem castQ_jH : castQ jH = pureQ 0 1 0 := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [castQ, pureQ, jH]

theorem castQ_kH : castQ kH = pureQ 0 0 1 := by
  rw [kH_eq]; refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [castQ, pureQ]

theorem castQ_neg (x : HH) : castQ (-x) = scaleQ (-1) (castQ x) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [castQ, scaleQ]

theorem scaleQ_neg_one_pureQ (a b c : ℝ) : scaleQ (-1) (pureQ a b c) = pureQ (-a) (-b) (-c) := by
  refine CD.ext (CD.ext ?_ ?_) (CD.ext ?_ ?_) <;> simp [scaleQ, pureQ]

/-- The six products of distinct positions. -/
theorem the_six_products :
    iH * jH = kH ∧ jH * kH = iH ∧ kH * iH = jH ∧
    iH * kH = -jH ∧ jH * iH = -kH ∧ kH * jH = -iH := by decide

/-- **F — the points each pair reads.** -/
theorem the_points_of_each_pair (s r : ℝ) :
    scaleQ s (castQ jH) + scaleQ r (castQ (iH * jH)) = pureQ 0 s r ∧
    scaleQ s (castQ kH) + scaleQ r (castQ (jH * kH)) = pureQ r 0 s ∧
    scaleQ s (castQ iH) + scaleQ r (castQ (kH * iH)) = pureQ s r 0 ∧
    scaleQ s (castQ kH) + scaleQ r (castQ (iH * kH)) = pureQ 0 (-r) s ∧
    scaleQ s (castQ iH) + scaleQ r (castQ (jH * iH)) = pureQ s 0 (-r) ∧
    scaleQ s (castQ jH) + scaleQ r (castQ (kH * jH)) = pureQ (-r) s 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := the_six_products
  rw [h1, h2, h3, h4, h5, h6]
  simp only [castQ_neg, castQ_iH, castQ_jH, castQ_kH, scaleQ_neg_one_pureQ, scale_add_pureQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact pureQ_congr (by ring) (by ring) (by ring)

/-! ## §3 — the two readings -/

theorem sign_neg {s : ℝ} (h : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases h with rfl | rfl <;> norm_num

/-- **F — THE POSITIVE READING IS THE BODY.** -/
theorem the_positive_reading_is_the_body (t : ℝ) : reading posPairs t = body t := by
  ext x
  constructor
  · rintro ⟨p, hp, s₁, s₂, h1, h2, rfl⟩
    simp only [posPairs, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).1]
      exact ⟨s₁, s₂, h1, h2, Or.inl rfl⟩
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).2.1]
      exact ⟨s₁, s₂, h1, h2, Or.inr (Or.inl rfl)⟩
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).2.2.1]
      exact ⟨s₁, s₂, h1, h2, Or.inr (Or.inr rfl)⟩
  · rintro ⟨s₁, s₂, h1, h2, rfl | rfl | rfl⟩
    · exact ⟨(iH, jH), by simp [posPairs], s₁, s₂, h1, h2,
        ((the_points_of_each_pair s₁ (s₂ * t)).1).symm⟩
    · exact ⟨(jH, kH), by simp [posPairs], s₁, s₂, h1, h2,
        ((the_points_of_each_pair s₁ (s₂ * t)).2.1).symm⟩
    · exact ⟨(kH, iH), by simp [posPairs], s₁, s₂, h1, h2,
        ((the_points_of_each_pair s₁ (s₂ * t)).2.2.1).symm⟩

/-- **F — THE NEGATIVE READING IS THE BODY REVERSED.** -/
theorem the_negative_reading_is_the_reversed_body (t : ℝ) :
    reading negPairs t = swapIJ '' body t := by
  ext x
  constructor
  · rintro ⟨p, hp, s₁, s₂, h1, h2, rfl⟩
    simp only [negPairs, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).2.2.2.1]
      refine ⟨pureQ (-s₂ * t) 0 s₁, ⟨s₁, -s₂, h1, sign_neg h2, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [swapIJ_pureQ]; exact pureQ_congr (by ring) (by ring) rfl
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).2.2.2.2.1]
      refine ⟨pureQ 0 s₁ (-s₂ * t), ⟨s₁, -s₂, h1, sign_neg h2, Or.inl rfl⟩, ?_⟩
      rw [swapIJ_pureQ]; exact pureQ_congr rfl rfl (by ring)
    · rw [(the_points_of_each_pair s₁ (s₂ * t)).2.2.2.2.2]
      refine ⟨pureQ s₁ (-s₂ * t) 0, ⟨s₁, -s₂, h1, sign_neg h2, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [swapIJ_pureQ]; exact pureQ_congr (by ring) rfl rfl
  · rintro ⟨y, ⟨s₁, s₂, h1, h2, rfl | rfl | rfl⟩, rfl⟩ <;> rw [swapIJ_pureQ]
    · refine ⟨(jH, iH), by simp [negPairs], s₁, -s₂, h1, sign_neg h2, ?_⟩
      rw [(the_points_of_each_pair s₁ (-s₂ * t)).2.2.2.2.1]
      exact pureQ_congr rfl rfl (by ring)
    · refine ⟨(iH, kH), by simp [negPairs], s₁, -s₂, h1, sign_neg h2, ?_⟩
      rw [(the_points_of_each_pair s₁ (-s₂ * t)).2.2.2.1]
      exact pureQ_congr rfl (by ring) rfl
    · refine ⟨(kH, jH), by simp [negPairs], s₁, -s₂, h1, sign_neg h2, ?_⟩
      rw [(the_points_of_each_pair s₁ (-s₂ * t)).2.2.2.2.2]
      exact pureQ_congr (by ring) rfl rfl

/-- `swapIJ` carries `body t` into itself exactly when its image is `body t`. -/
theorem image_eq_iff_preserves (t : ℝ) :
    swapIJ '' body t = body t ↔ ∀ x ∈ body t, swapIJ x ∈ body t := by
  constructor
  · intro h x hx; rw [← h]; exact ⟨x, hx, rfl⟩
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact h y hy
    · intro hx; exact ⟨swapIJ x, h x hx, swapIJ_involutive x⟩

/-- **F — THE TWO READINGS COINCIDE EXACTLY AT `t = 1`**, for `t > 0`. -/
theorem the_readings_coincide_iff (t : ℝ) (ht : 0 < t) :
    reading posPairs t = reading negPairs t ↔ t = 1 := by
  rw [the_positive_reading_is_the_body, the_negative_reading_is_the_reversed_body, eq_comm,
    image_eq_iff_preserves, swapIJ_preserves_the_body_iff t ht]

/-- **F — READING BOTH ORIENTATIONS GIVES THE BODY EXACTLY AT EQUILIBRIUM.** With no orientation
privileged, the reading of all ordered pairs of distinct positions is the twelve-point body exactly when
`Equilibrium t`, for `t > 0`. -/
theorem the_unprivileged_reading_is_the_body_iff_equilibrium (t : ℝ) (ht : 0 < t) :
    reading (posPairs ++ negPairs) t = body t ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t := by
  rw [RET.Convergence.JitterbugHalfSystolePassage.equilibrium_iff, reading_append,
    the_positive_reading_is_the_body, the_negative_reading_is_the_reversed_body,
    ← swapIJ_preserves_the_body_iff t ht]
  constructor
  · intro h x hx
    have : swapIJ x ∈ body t ∪ swapIJ '' body t := Or.inr ⟨x, hx, rfl⟩
    rw [h] at this; exact this
  · intro h
    rw [(image_eq_iff_preserves t).mpr h, Set.union_self]

/-! ## §4 — capstone -/

/-- **F (capstone) — the product reads the body.**

(i) For positions `u, v`, the product `u·v` is a position exactly on `posPairs` and the negative of a
position exactly on `negPairs`; the two lists partition the ordered pairs of distinct positions.
(ii) Reading over `ℝ` carries products to products.
(iii) The reading of `posPairs` is `body t`; the reading of `negPairs` is `swapIJ '' body t`.
(iv) For `t > 0` the two readings are equal exactly when `t = 1`, and the reading of both together is
`body t` exactly when `Equilibrium t`. -/
theorem the_product_reads_the_body :
    (∀ u ∈ units, ∀ v ∈ units,
      ((∃ w ∈ units, u * v = w) ↔ (u, v) ∈ posPairs) ∧
      ((∃ w ∈ units, u * v = -w) ↔ (u, v) ∈ negPairs)) ∧
    (∀ u ∈ units, ∀ v ∈ units,
      (u ≠ v ↔ ((u, v) ∈ posPairs ∨ (u, v) ∈ negPairs)) ∧
      ¬ ((u, v) ∈ posPairs ∧ (u, v) ∈ negPairs)) ∧
    (∀ x y : HH, castQ (x * y) = castQ x * castQ y) ∧
    (∀ t : ℝ, reading posPairs t = body t) ∧
    (∀ t : ℝ, reading negPairs t = swapIJ '' body t) ∧
    (∀ t : ℝ, 0 < t → (reading posPairs t = reading negPairs t ↔ t = 1)) ∧
    (∀ t : ℝ, 0 < t → (reading (posPairs ++ negPairs) t = body t ↔
      RET.Convergence.JitterbugHalfSystolePassage.Equilibrium t)) :=
  ⟨the_orientation_is_read_from_the_product, the_orientations_partition_the_pairs, castQ_mul,
   the_positive_reading_is_the_body, the_negative_reading_is_the_reversed_body,
   the_readings_coincide_iff, the_unprivileged_reading_is_the_body_iff_equilibrium⟩

/-! ## Axiom footprint -/

#print axioms the_orientation_is_read_from_the_product
#print axioms the_orientations_partition_the_pairs
#print axioms castQ_mul
#print axioms the_points_of_each_pair
#print axioms the_positive_reading_is_the_body
#print axioms the_negative_reading_is_the_reversed_body
#print axioms the_readings_coincide_iff
#print axioms the_unprivileged_reading_is_the_body_iff_equilibrium
#print axioms the_product_reads_the_body

end RET.Convergence.TheProductReadsTheBody
