/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheVertexsReturnCarriesItsWindings — at an interior vertex, the corners together with each passage
  orbit's shortfall from four quarter-turns are read by the depth-2 lift and by the carry at the lift's
  period: the lift reads the real unit at every interior vertex, the carry's residue is always nothing,
  and its carried count is half the closure count, at most one; it is one exactly when the corners less
  the crossings back plus the passages are two, and then the arranged edges' lifted holonomies close once

## §1 — the lift's period

The lifted quarter-turn `Q` has period eight: four quarter-turns read `−1`, not the real unit
(`one_winding_is_not_the_unit`), and eight read the real unit (`Q_pow_eight`). So the carry at the lift's
period has modulus eight, and eight quarter-turns carry as one completed passage: residue `0`, carried
`1` (`eight_quarter_turns_carry_once`), as `TheLegsForceTheDoubling.completion_carries_and_rebases`
carries a completed passage at modulus one.

## §2 — the vertex's total, read twice

`total hI = C + Σ (4 − d)`, over the passage orbits. It is `4 · (C − F + E)` and a multiple of eight
(`EachExchangeMovesTheClosuresByOne.the_stars_total_is_a_multiple_of_eight`). So:

  > **`the_lift_reads_the_real_unit`** — `Q ^ total = 1` at every interior vertex;
  > **`the_carry_of_the_total`** — at modulus eight the residue is `0` and the total is eight times the
  > carried count, whose double is `C − F + E` (`two_windings_are_the_closure_count`);
  > **`windings_le_one`** — the carried count is at most one.

## §3 — one carried winding

  > **`windings_eq_one_iff`** — the carried count is one exactly when `C − F + E = 2`, exactly when the
  > total is eight, the carry of one completed passage;
  > **`one_winding_closes_once`** — then every return step keeps closures apart, and the arranged edges'
  > lifted holonomies close once (`TheReturnLegCarriesEveryClosure`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheReturnLegCarriesEveryClosure
import RET.Convergence.EachExchangeMovesTheClosuresByOne
import RET.Convergence.TheLegsForceTheDoubling
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheVertexsReturnCarriesItsWindings

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc part)
open RET.Convergence.TheStarsLiftedHolonomiesCloseOnce (Lv Q m1 Q_pow_four m1_sq)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS inv_rho_sigma the_star_count sigma_sigma sigma_ne)

/-! ## §1 — the lift's period -/

/-- **F — one winding, four quarter-turns, reads `−1`: not the real unit.** -/
theorem one_winding_is_not_the_unit : Q ^ 4 = m1 ∧ m1 ≠ 1 :=
  ⟨Q_pow_four, fun h => absurd (congrArg Subtype.val h) (by decide)⟩

/-- **F — two windings, eight quarter-turns, read the real unit.** -/
theorem Q_pow_eight : Q ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, Q_pow_four, sq, m1_sq]

/-- **F — the lift reads every multiple of eight as the real unit.** -/
theorem Q_zpow_eight_mul (k : ℤ) : Q ^ ((8 : ℤ) * k) = 1 := by
  rw [zpow_mul, show ((8 : ℤ)) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast, Q_pow_eight, one_zpow]

/-- **F — the carry at modulus eight returns a multiple of eight with residue `0` and carried count its
eighth.** -/
theorem carry_of_a_multiple_of_eight (k : ℤ) :
    residue 8 ((8 * k : ℤ) : ℝ) = 0 ∧ carried 8 ((8 * k : ℤ) : ℝ) = k := by
  have hc : carried 8 ((8 * k : ℤ) : ℝ) = k := by
    unfold carried
    rw [show (((8 * k : ℤ) : ℝ)) / 8 = (k : ℝ) by push_cast; ring, Int.floor_intCast]
  refine ⟨?_, hc⟩
  unfold residue
  rw [show ⌊(((8 * k : ℤ) : ℝ)) / 8⌋ = k from hc]
  push_cast; ring

/-- **F — EIGHT QUARTER-TURNS CARRY AS ONE COMPLETED PASSAGE**: residue `0`, carried `1`, as a
completed passage carries at modulus one. -/
theorem eight_quarter_turns_carry_once :
    residue 8 8 = 0 ∧ carried 8 8 = 1 ∧ residue 1 1 = 0 ∧ carried 1 1 = 1 := by
  have h := carry_of_a_multiple_of_eight 1
  norm_num at h
  obtain ⟨-, -, h3, h4, -⟩ :=
    RET.Convergence.TheLegsForceTheDoubling.completion_carries_and_rebases 0
  exact ⟨h.1, h.2, h3, h4⟩

/-! ## §2 — the vertex's total, read twice -/

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- The vertex's **total**: its corners, and each passage orbit's shortfall from four quarter-turns. -/
noncomputable def total (hI : Interior G v) : ℤ :=
  (cyc (rho (G := G) v) : ℤ) +
    ∑ P ∈ Finset.univ.image (part (SameCycle (passS hI))), (4 - (P.card : ℤ))

/-- The vertex's **closure count**: corners less crossings back plus passages. -/
noncomputable def closureCount (hI : Interior G v) : ℤ :=
  (cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI)

/-- The **windings the carry counts**: the total's carried count at the lift's period. -/
noncomputable def windings (hI : Interior G v) : ℤ := carried 8 (total hI : ℝ)

theorem total_eq (hI : Interior G v) : total hI = 4 * closureCount hI :=
  (RET.Convergence.EachExchangeMovesTheClosuresByOne.the_stars_total_is_a_multiple_of_eight hI).1

theorem total_eight_dvd (hI : Interior G v) : (8 : ℤ) ∣ total hI :=
  (RET.Convergence.EachExchangeMovesTheClosuresByOne.the_stars_total_is_a_multiple_of_eight hI).2

/-- **F — THE LIFT READS THE REAL UNIT at every interior vertex.** -/
theorem the_lift_reads_the_real_unit (hI : Interior G v) : Q ^ total hI = 1 := by
  obtain ⟨k, hk⟩ := total_eight_dvd hI
  rw [hk]; exact Q_zpow_eight_mul k

/-- **F — THE CARRY OF THE TOTAL.** At the lift's period the residue is `0`, and the total is eight
times the carried count. -/
theorem the_carry_of_the_total (hI : Interior G v) :
    residue 8 (total hI : ℝ) = 0 ∧ total hI = 8 * windings hI := by
  obtain ⟨k, hk⟩ := total_eight_dvd hI
  have h := carry_of_a_multiple_of_eight k
  unfold windings
  rw [hk]
  exact ⟨h.1, by rw [h.2]⟩

/-- **F — twice the carried count is the closure count.** -/
theorem two_windings_are_the_closure_count (hI : Interior G v) :
    2 * windings hI = closureCount hI := by
  have h1 := (the_carry_of_the_total hI).2
  have h2 := total_eq hI
  omega

/-- **F — THE CARRIED COUNT IS AT MOST ONE.** -/
theorem windings_le_one (hI : Interior G v) : windings hI ≤ 1 := by
  have h := two_windings_are_the_closure_count hI
  obtain ⟨-, -, hle⟩ := the_star_count hI
  unfold closureCount at h
  omega

/-! ## §3 — one carried winding -/

/-- **F — ONE CARRIED WINDING IS THE CLOSURE COUNT TWO, AND THE TOTAL EIGHT** — the carry of one
completed passage. -/
theorem windings_eq_one_iff (hI : Interior G v) :
    (windings hI = 1 ↔ closureCount hI = 2) ∧ (windings hI = 1 ↔ total hI = 8) := by
  have h := two_windings_are_the_closure_count hI
  have h2 := (the_carry_of_the_total hI).2
  constructor <;> constructor <;> intro hh <;> omega

/-- **F — ONE CARRIED WINDING CLOSES ONCE.** With the carried count one, every return step keeps
closures apart, and the arranged edges — read in reverse, each with its start's lift carried back along
its basing path and its passage period as valence — close once. -/
theorem one_winding_closes_once (hI : Interior G v) (h1 : windings hI = 1) :
    RET.Convergence.TheReturnLegCarriesEveryClosure.TheReturnKeepsApart hI ∧
    ∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce
        (xs.reverse.map (RET.Convergence.TheStarsLiftedHolonomiesCloseOnce.edgeOf hI)) := by
  have hc := (windings_eq_one_iff hI).1.mp h1
  obtain ⟨-, h2, -⟩ := the_star_count hI
  have hχ : 2 * cyc ((rho (G := G) v)⁻¹ * sigma hI) + 2 * cyc (rho (G := G) v)⁻¹ =
      Fintype.card (StarFlag G v) + 4 := by
    rw [inv_rho_sigma, RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.cyc_inv']
    unfold closureCount at hc
    omega
  have hret : RET.Convergence.TheReturnLegCarriesEveryClosure.TheReturnKeepsApart hI :=
    RET.Convergence.TheReturnLegCarriesEveryClosure.the_count_meets_the_clause
      (sigma_sigma hI) (sigma_ne hI) hχ
  exact ⟨hret,
    RET.Convergence.TheReturnLegCarriesEveryClosure.the_star_closes_once_of_the_return hI hret⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the vertex's return carries its windings.**

(i) One winding of the lift reads `−1`; two read the real unit; and eight quarter-turns carry as one
completed passage, residue `0`, carried `1`.
(ii) At every interior vertex the lift reads the total as the real unit, the carry at the lift's period
leaves residue `0`, twice the carried count is the closure count, and the carried count is at most one.
(iii) The carried count is one exactly when the closure count is two, exactly when the total is eight;
and then the arranged edges' lifted holonomies close once. -/
theorem the_vertexs_return_carries_its_windings (hI : Interior G v) :
    (Q ^ 4 = m1 ∧ m1 ≠ 1 ∧ Q ^ 8 = 1) ∧
    (residue 8 8 = 0 ∧ carried 8 8 = 1) ∧
    Q ^ total hI = 1 ∧
    (residue 8 (total hI : ℝ) = 0 ∧ total hI = 8 * windings hI) ∧
    2 * windings hI = closureCount hI ∧
    windings hI ≤ 1 ∧
    ((windings hI = 1 ↔ closureCount hI = 2) ∧ (windings hI = 1 ↔ total hI = 8)) :=
  ⟨⟨one_winding_is_not_the_unit.1, one_winding_is_not_the_unit.2, Q_pow_eight⟩,
   ⟨eight_quarter_turns_carry_once.1, eight_quarter_turns_carry_once.2.1⟩,
   the_lift_reads_the_real_unit hI, the_carry_of_the_total hI,
   two_windings_are_the_closure_count hI, windings_le_one hI, windings_eq_one_iff hI⟩

/-! ## Axiom footprint -/

#print axioms one_winding_is_not_the_unit
#print axioms Q_pow_eight
#print axioms Q_zpow_eight_mul
#print axioms carry_of_a_multiple_of_eight
#print axioms eight_quarter_turns_carry_once
#print axioms the_lift_reads_the_real_unit
#print axioms the_carry_of_the_total
#print axioms two_windings_are_the_closure_count
#print axioms windings_le_one
#print axioms windings_eq_one_iff
#print axioms one_winding_closes_once
#print axioms the_vertexs_return_carries_its_windings

end RET.Convergence.TheVertexsReturnCarriesItsWindings
