/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSectorsShareThePassagesEnergy — an equal split of a passage into `N` parts has self-composition
  total `N · (s / N)² = s² / N`, one `N`-th of the composed passage's `s²`; a split over the three
  positions carried by no privileged position is equal; carried on the three anticommuting positions it
  self-composes to `−systole² / 3`, the cross-compositions of distinct positions anticommuting; carried
  on two it self-composes to `−systole² / 2`; one leg alone to `−systole² / 4`

## §1 — the share law

For `N > 0`, `N · (s / N)² = s² / N` (`the_share_law`): the parts' self-compositions of an equal
`N`-split total one `N`-th of the composed passage's `s²`.

## §2 — no privileged position

A split `c : Fin 3 → ℝ` carried to itself by the rotation of the three positions, with `∑ c = s`, has
every part `s / 3` (`no_privileged_position`).

## §3 — the three positions

On the three anticommuting positions (`ThePositionsAreTheAnticommutingUnits.pureQ`), the equal split of
`systole` self-composes to `−systole² / 3` (`three_positions_share`); two distinct positions anticommute
(`distinct_positions_anticommute`).

## §4 — two positions and one leg

The two legs at the weld self-compose to `−systole² / 2`, one leg alone to `−systole² / 4`
(`two_legs_share`, `one_leg_share`; from `TheGranularCouplingCarriesTheLegsOnTheirPositions`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions

namespace RET.Convergence.TheSectorsShareThePassagesEnergy

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ conjR square_is_minus_the_norm
  anticommute_iff_perp)
open RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
  (carriedLegs forwardAtD the_self_composition_is_the_sum_of_the_legs each_leg_at_the_weld)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi systole)

/-! ## §1 — the share law -/

/-- **F — THE SHARE LAW.** -/
theorem the_share_law (s : ℝ) {N : ℕ} (hN : 0 < N) : (N : ℝ) * (s / N) ^ 2 = s ^ 2 / N := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-! ## §2 — no privileged position -/

/-- **F — NO PRIVILEGED POSITION**: a split of `s` over three positions carried to itself by their
rotation has every part `s / 3`. -/
theorem no_privileged_position {s : ℝ} (c : Fin 3 → ℝ) (h : ∀ i, c (finRotate 3 i) = c i)
    (hs : ∑ i, c i = s) : ∀ i, c i = s / 3 := by
  have h0 : c 1 = c 0 := by simpa using h 0
  have h1 : c 2 = c 1 := by simpa using h 1
  rw [Fin.sum_univ_three] at hs
  intro i
  fin_cases i <;> simp <;> linarith

/-! ## §3 — the three positions -/

/-- **F — THE EQUAL SPLIT OVER THE THREE POSITIONS SELF-COMPOSES TO `−systole² / 3`.** -/
theorem three_positions_share :
    pureQ (systole / 3) (systole / 3) (systole / 3) * pureQ (systole / 3) (systole / 3) (systole / 3) =
      (⟨⟨-(systole ^ 2 / 3), 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [square_is_minus_the_norm conjR]
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -(systole / 3 * (systole / 3) + systole / 3 * (systole / 3) + systole / 3 * (systole / 3)) = _
  ring

/-- **F — two distinct positions anticommute**, so their cross-compositions cancel. -/
theorem distinct_positions_anticommute (a b c : ℝ) :
    pureQ a 0 0 * pureQ 0 b 0 = -(pureQ 0 b 0 * pureQ a 0 0) ∧
    pureQ 0 b 0 * pureQ 0 0 c = -(pureQ 0 0 c * pureQ 0 b 0) ∧
    pureQ a 0 0 * pureQ 0 0 c = -(pureQ 0 0 c * pureQ a 0 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [anticommute_iff_perp conjR] <;> ring

/-! ## §4 — two positions and one leg -/

/-- **F — the two legs at the weld self-compose to `−systole² / 2`.** -/
theorem two_legs_share :
    carriedLegs (1 / 2) * carriedLegs (1 / 2) = (⟨⟨-(systole ^ 2 / 2), 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [the_self_composition_is_the_sum_of_the_legs]
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -((systole * (1 / 2)) ^ 2 + (systole * (1 - 1 / 2)) ^ 2) = _
  ring

/-- **F — one leg alone self-composes to `−systole² / 4`.** -/
theorem one_leg_share :
    forwardAtD (1 / 2) * forwardAtD (1 / 2) = (⟨⟨-(systole ^ 2 / 4), 0⟩, 0⟩ : CD (CD ℝ)) := by
  rw [each_leg_at_the_weld.1]
  refine CD.ext (CD.ext ?_ rfl) rfl
  show -(Real.log phi ^ 2) = -(systole ^ 2 / 4)
  unfold systole; ring

/-! ## §5 — capstone -/

/-- **F (capstone) — the sectors share the passage's energy.**
(i) An equal `N`-split's parts total one `N`-th of the composed passage's `s²`.
(ii) A split over three positions with no privileged position is equal.
(iii) The equal split over the three positions self-composes to `−systole² / 3`, and distinct positions
anticommute.
(iv) Two legs at the weld self-compose to `−systole² / 2`, one leg alone to `−systole² / 4`. -/
theorem the_sectors_share_the_passages_energy :
    (∀ (s : ℝ) (N : ℕ), 0 < N → (N : ℝ) * (s / N) ^ 2 = s ^ 2 / N) ∧
    (∀ (s : ℝ) (c : Fin 3 → ℝ), (∀ i, c (finRotate 3 i) = c i) → ∑ i, c i = s → ∀ i, c i = s / 3) ∧
    pureQ (systole / 3) (systole / 3) (systole / 3) * pureQ (systole / 3) (systole / 3) (systole / 3) =
      (⟨⟨-(systole ^ 2 / 3), 0⟩, 0⟩ : CD (CD ℝ)) ∧
    carriedLegs (1 / 2) * carriedLegs (1 / 2) = (⟨⟨-(systole ^ 2 / 2), 0⟩, 0⟩ : CD (CD ℝ)) ∧
    forwardAtD (1 / 2) * forwardAtD (1 / 2) = (⟨⟨-(systole ^ 2 / 4), 0⟩, 0⟩ : CD (CD ℝ)) :=
  ⟨fun s _ hN => the_share_law s hN, fun _ c h hs => no_privileged_position c h hs,
   three_positions_share, two_legs_share, one_leg_share⟩

/-! ## Axiom footprint -/

#print axioms the_share_law
#print axioms no_privileged_position
#print axioms three_positions_share
#print axioms distinct_positions_anticommute
#print axioms the_sectors_share_the_passages_energy

end RET.Convergence.TheSectorsShareThePassagesEnergy
