/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAnticommutingCarryKeepsHalfTheRungsSquare — the rung's squared radial length splits into the two
  legs' squares and twice their cross product; carried onto the anticommuting positions the cross
  products cancel and the self part is kept; the kept part is exactly half the rung's square only at
  the weld, where it is `2 (log φ)² = systole · log φ`, its least value, and the cross coefficient is
  `(log φ)²`, its greatest value, a quarter of the rung's square

## §1 — the rung's square splits

A passage split at depth `p` has a forward leg of radial reading `systole · p` and a return leg of
radial reading `systole · (1 − p)`; together they are the rung, `systole`. Its square is the **self
part** `legsSelf p` — the sum of the two legs' squares — plus twice the **cross coefficient**
`legsCross p = systole² · p (1 − p)`, the product of the two legs (`the_rung_square_splits`).

## §2 — the carry keeps the self part

Carried onto the positions of `D` and `S`
(`TheGranularCouplingCarriesTheLegsOnTheirPositions.carriedLegs`), the passage squares to the pure
ambient content `−legsSelf p` (`the_carry_keeps_the_self_part`): the forward leg composed with the
return leg is `legsCross p` on the bridge's position, and the two orders sum to zero
(`the_cross_parts_cancel`).

## §3 — half exactly at the weld

The kept part is half the rung's square exactly when `p = ½` (`keeps_half_iff_weld`), equivalently
exactly when the self part equals twice the cross coefficient (`self_eq_twice_cross_iff_weld`). For
every split the kept part is at least half the rung's square (`the_weld_keeps_the_least`) and the
cross coefficient is at most a quarter of it (`the_weld_crosses_the_most`).

## §4 — at the weld

`legsSelf ½ = 2 (log φ)² = systole · log φ = systole² / 2`, twice each leg's square `(log φ)²`;
`legsCross ½ = (log φ)² = (systole / 2)²`, a quarter of `systole²` (`at_the_weld`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions

namespace RET.Convergence.TheAnticommutingCarryKeepsHalfTheRungsSquare

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carry carriedLegs forwardAtD returnAtS the_self_composition_is_the_sum_of_the_legs
   the_cross_composition_is_at_the_bridge the_cross_compositions_cancel)

/-! ## §1 — the rung's square splits -/

/-- The **self part** of a passage split at `p`: the sum of the two legs' squared radial readings. -/
noncomputable def legsSelf (p : ℝ) : ℝ := (systole * p) ^ 2 + (systole * (1 - p)) ^ 2

/-- The **cross coefficient**: the product of the two legs' radial readings. -/
noncomputable def legsCross (p : ℝ) : ℝ := systole ^ 2 * (p * (1 - p))

/-- **F — the two legs together are the rung.** -/
theorem the_legs_make_the_rung (p : ℝ) : systole * p + systole * (1 - p) = systole := by ring

/-- **F — THE RUNG'S SQUARE SPLITS** into the self part and twice the cross coefficient. -/
theorem the_rung_square_splits (p : ℝ) : systole ^ 2 = legsSelf p + 2 * legsCross p := by
  unfold legsSelf legsCross; ring

/-! ## §2 — the carry keeps the self part -/

/-- **F — THE CARRY KEEPS THE SELF PART**: the carried passage squares to `−legsSelf p` on the
ambient. -/
theorem the_carry_keeps_the_self_part (p : ℝ) :
    carriedLegs p * carriedLegs p = (⟨⟨-legsSelf p, 0⟩, 0⟩ : CD (CD ℝ)) :=
  the_self_composition_is_the_sum_of_the_legs p

/-- **F — the forward leg composed with the return leg is the cross coefficient on the bridge's
position.** -/
theorem the_cross_part_is_at_the_bridge (p : ℝ) :
    forwardAtD p * returnAtS p = carry 0 (legsCross p) 0 :=
  the_cross_composition_is_at_the_bridge p

/-- **F — THE CROSS PARTS CANCEL**: the two orders sum to zero. -/
theorem the_cross_parts_cancel (p : ℝ) :
    forwardAtD p * returnAtS p + returnAtS p * forwardAtD p = 0 := by
  rw [the_cross_compositions_cancel p, add_neg_cancel]

/-! ## §3 — half exactly at the weld -/

/-- **F — THE KEPT PART IS HALF THE RUNG'S SQUARE EXACTLY AT THE WELD.** -/
theorem keeps_half_iff_weld (p : ℝ) : legsSelf p = systole ^ 2 / 2 ↔ p = 1 / 2 := by
  have hs : systole ^ 2 ≠ 0 := pow_ne_zero 2 systole_pos.ne'
  have key : legsSelf p - systole ^ 2 / 2 = systole ^ 2 * (2 * p - 1) ^ 2 / 2 := by
    unfold legsSelf; ring
  constructor
  · intro h
    have h0 : systole ^ 2 * (2 * p - 1) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hs
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linarith
  · intro h; subst h; unfold legsSelf; ring

/-- **F — equivalently, the self part equals twice the cross coefficient exactly at the weld.** -/
theorem self_eq_twice_cross_iff_weld (p : ℝ) : legsSelf p = 2 * legsCross p ↔ p = 1 / 2 := by
  rw [← keeps_half_iff_weld]
  have h := the_rung_square_splits p
  constructor <;> intro h' <;> linarith

/-- **F — every split keeps at least half the rung's square.** -/
theorem the_weld_keeps_the_least (p : ℝ) : systole ^ 2 / 2 ≤ legsSelf p := by
  have : legsSelf p - systole ^ 2 / 2 = systole ^ 2 * (2 * p - 1) ^ 2 / 2 := by
    unfold legsSelf; ring
  have : 0 ≤ systole ^ 2 * (2 * p - 1) ^ 2 / 2 := by positivity
  linarith

/-- **F — every split's cross coefficient is at most a quarter of the rung's square.** -/
theorem the_weld_crosses_the_most (p : ℝ) : legsCross p ≤ systole ^ 2 / 4 := by
  have : systole ^ 2 / 4 - legsCross p = systole ^ 2 * (2 * p - 1) ^ 2 / 4 := by
    unfold legsCross; ring
  have : 0 ≤ systole ^ 2 * (2 * p - 1) ^ 2 / 4 := by positivity
  linarith

/-! ## §4 — at the weld -/

/-- **F — AT THE WELD** the kept part is `2 (log φ)² = systole · log φ = systole² / 2`, twice each
leg's square `(log φ)²`, and the cross coefficient is `(log φ)² = (systole / 2)²`, a quarter of
`systole²`. -/
theorem at_the_weld :
    legsSelf (1 / 2) = 2 * Real.log phi ^ 2 ∧
    legsSelf (1 / 2) = systole * Real.log phi ∧
    legsSelf (1 / 2) = systole ^ 2 / 2 ∧
    (systole * (1 / 2)) ^ 2 = Real.log phi ^ 2 ∧
    legsCross (1 / 2) = Real.log phi ^ 2 ∧
    legsCross (1 / 2) = (systole / 2) ^ 2 ∧
    legsCross (1 / 2) = systole ^ 2 / 4 := by
  unfold legsSelf legsCross systole
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the anticommuting carry keeps half the rung's square.**
(i) The rung's square is the self part plus twice the cross coefficient.
(ii) Carried onto the anticommuting positions the passage squares to minus the self part; the forward
leg composed with the return leg is the cross coefficient on the bridge's position, and the two
orders cancel.
(iii) The kept part is half the rung's square exactly at `p = ½`, equivalently exactly when it is
twice the cross coefficient; every split keeps at least half and crosses at most a quarter.
(iv) At the weld the kept part is `2 (log φ)² = systole · log φ = systole² / 2`, each leg's square is
`(log φ)²`, and the cross coefficient is `(log φ)² = systole² / 4`. -/
theorem the_anticommuting_carry_keeps_half_the_rungs_square :
    (∀ p : ℝ, systole ^ 2 = legsSelf p + 2 * legsCross p) ∧
    (∀ p : ℝ, carriedLegs p * carriedLegs p = (⟨⟨-legsSelf p, 0⟩, 0⟩ : CD (CD ℝ)) ∧
      forwardAtD p * returnAtS p = carry 0 (legsCross p) 0 ∧
      forwardAtD p * returnAtS p + returnAtS p * forwardAtD p = 0) ∧
    (∀ p : ℝ, legsSelf p = systole ^ 2 / 2 ↔ p = 1 / 2) ∧
    (∀ p : ℝ, legsSelf p = 2 * legsCross p ↔ p = 1 / 2) ∧
    (∀ p : ℝ, systole ^ 2 / 2 ≤ legsSelf p ∧ legsCross p ≤ systole ^ 2 / 4) ∧
    (legsSelf (1 / 2) = 2 * Real.log phi ^ 2 ∧ legsSelf (1 / 2) = systole * Real.log phi ∧
      (systole * (1 / 2)) ^ 2 = Real.log phi ^ 2 ∧
      legsCross (1 / 2) = Real.log phi ^ 2 ∧ legsCross (1 / 2) = systole ^ 2 / 4) :=
  ⟨the_rung_square_splits,
   fun p => ⟨the_carry_keeps_the_self_part p, the_cross_part_is_at_the_bridge p,
     the_cross_parts_cancel p⟩,
   keeps_half_iff_weld, self_eq_twice_cross_iff_weld,
   fun p => ⟨the_weld_keeps_the_least p, the_weld_crosses_the_most p⟩,
   ⟨at_the_weld.1, at_the_weld.2.1, at_the_weld.2.2.2.1, at_the_weld.2.2.2.2.1,
    at_the_weld.2.2.2.2.2.2⟩⟩

/-! ## Axiom footprint -/

#print axioms the_legs_make_the_rung
#print axioms the_rung_square_splits
#print axioms the_carry_keeps_the_self_part
#print axioms the_cross_part_is_at_the_bridge
#print axioms the_cross_parts_cancel
#print axioms keeps_half_iff_weld
#print axioms self_eq_twice_cross_iff_weld
#print axioms the_weld_keeps_the_least
#print axioms the_weld_crosses_the_most
#print axioms at_the_weld
#print axioms the_anticommuting_carry_keeps_half_the_rungs_square

end RET.Convergence.TheAnticommutingCarryKeepsHalfTheRungsSquare
