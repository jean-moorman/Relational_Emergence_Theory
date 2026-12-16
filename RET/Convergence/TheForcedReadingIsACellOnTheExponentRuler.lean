/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheForcedReadingIsACellOnTheExponentRuler — the forced reading at `s` is a cell on the exponent ruler,
  its forward end at `s/2` and its return end at `½ − s/2`, exchanged by the poles' exchange; it closes
  exactly when its ends coincide, at the weld; at a vanishing, the value-level closure holds, and the
  cell's closure is the binary orbit being one point; and the reading carries the cell's ends into the
  ambient exactly when the cell closes

## §1 — the realized cell

The fold reads the forward leg at the exponent `s/2` and the return leg at `½ − s/2`
(`TheTotalIsThePassage.the_total_is_the_passage`). On the exponent ruler, whose ends `0` and `½` the poles'
exchange `σ ↦ ½ − σ` swaps (`TheSpectralPoleReadingIsUnique.the_poles_exchange`), the cell's **forward
end** is `Re (s/2)` and its **return end** `Re (½ − s/2)` (`fwdEnd`, `retEnd`). The exchange carries each
end to the other (`the_exchange_swaps_the_ends`), and the forward end less the return end is the
granular-ambient coupling's radial coordinate (`the_ends_differ_by_the_radial`). The cell **closes** when
its two ends coincide (`CellCloses`): exactly at the exchange's fixed point `¼`, exactly at the weld
(`the_cell_closes_iff`).

## §2 — the target, stated in the cell

At a vanishing the value-level closure holds: the return leg's reading undoes the forward leg's
(`at_a_vanishing_the_values_close`). The cell's closure there is the binary orbit being one point
(`the_cell_closes_iff_the_orbit_is_one_point`), which is what the shipped "forward leg out of the reading"
unfolds to (`the_old_forward_leg_is_the_orbit_being_one_point`). Every vanishing's cell closes exactly when
`RiemannHypothesis` holds (`riemannHypothesis_iff_every_vanishing_cell_closes`).

## §3 — the reading at a node, and carry-not-erasure

At a vanishing the total's reading sends both ends of the orbit to one value
(`the_reading_at_a_vanishing_is_constant`). The reading carries the ends — it is injective on the orbit —
exactly when the cell closes (`the_reading_carries_iff_the_cell_closes`). A return that carries into the
ambient, with the reading's own carrier as the only sink, is injective
(`PlasticRegisterIsForced.sink_subsingleton_forces_injective`), so the cell closes
(`a_carrying_return_closes_the_cell`); and when the cell closes the reading is such a return
(`the_closed_cell_returns_into_the_ambient`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheVanishingsReadingIsNothing
import RET.Convergence.TheTotalIsThePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler

open Complex
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.TheArenasSymmetryIsTheEndsExchange (Vanishing binaryOrbit binaryOrbit_subsingleton_iff)
open RET.Convergence.TheVanishingsReadingIsNothing
  (readingCarrier ret the_vanishing_reads_nothing_at_both_ends the_vanishings_reading_is_positive_nothing
   a_forward_leg_exists_iff riemannHypothesis_iff_every_vanishing_has_a_forward_leg)
open RET.Convergence.TheTotalIsThePassage (legReading node_iff_the_legs_are_inverse)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (positiveNothing_iff)

/-! ## §1 — the realized cell -/

/-- The cell's **forward end** on the exponent ruler. -/
noncomputable def fwdEnd (s : ℂ) : ℝ := (s / 2).re

/-- The cell's **return end** on the exponent ruler. -/
noncomputable def retEnd (s : ℂ) : ℝ := (1 / 2 - s / 2).re

theorem fwdEnd_eq (s : ℂ) : fwdEnd s = s.re / 2 := by simp [fwdEnd]

theorem retEnd_eq (s : ℂ) : retEnd s = 1 / 2 - s.re / 2 := by simp [retEnd]

/-- **F — the poles' exchange `σ ↦ ½ − σ` carries each end to the other.** -/
theorem the_exchange_swaps_the_ends (s : ℂ) :
    retEnd s = 1 / 2 - fwdEnd s ∧ fwdEnd s = 1 / 2 - retEnd s := by
  rw [fwdEnd_eq, retEnd_eq]; constructor <;> ring

/-- **F — the forward end less the return end is the coupling's radial coordinate.** -/
theorem the_ends_differ_by_the_radial (s : ℂ) : fwdEnd s - retEnd s = radialDisp s := by
  rw [fwdEnd_eq, retEnd_eq]; simp [radialDisp]; ring

/-- The cell **closes**: its forward end and its return end coincide. -/
def CellCloses (s : ℂ) : Prop := fwdEnd s = retEnd s

/-- **F — THE CELL CLOSES EXACTLY AT THE EXCHANGE'S FIXED POINT, EXACTLY AT THE WELD.** -/
theorem the_cell_closes_iff (s : ℂ) :
    (CellCloses s ↔ fwdEnd s = 1 / 4) ∧ (CellCloses s ↔ radialDisp s = 0) ∧
    (CellCloses s ↔ s.re = 1 / 2) := by
  unfold CellCloses
  rw [fwdEnd_eq, retEnd_eq]
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  simp only [radialDisp]
  constructor <;> intro h <;> linarith

/-! ## §2 — the target, stated in the cell -/

/-- **F — at a vanishing the values close**: the return leg's reading undoes the forward leg's. -/
theorem at_a_vanishing_the_values_close {z : ℂ} (hz : Vanishing z) :
    legReading (1 / 2 - quarterTurn z / 2) = -legReading (quarterTurn z / 2) := by
  obtain ⟨h0, h1, h⟩ := hz
  exact (node_iff_the_legs_are_inverse h0 h1).mp h

/-- **F — at a vanishing the cell closes exactly when the binary orbit is one point.** -/
theorem the_cell_closes_iff_the_orbit_is_one_point (z : ℂ) :
    CellCloses (quarterTurn z) ↔ Subsingleton (binaryOrbit z) := by
  rw [(the_cell_closes_iff _).2.2, binaryOrbit_subsingleton_iff,
    RET.Convergence.TheNodesFormTheKleinOrbits.a_node_is_fixed_by_conjugation_iff_on_the_weld]

/-- **F — the shipped "forward leg out of the reading" is the orbit being one point.** -/
theorem the_old_forward_leg_is_the_orbit_being_one_point {z : ℂ} (hz : Vanishing z) :
    (∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
      Subsingleton (binaryOrbit z) := by
  rw [a_forward_leg_exists_iff hz, binaryOrbit_subsingleton_iff]

/-- **F — every vanishing's cell closes exactly when `RiemannHypothesis` holds.** -/
theorem riemannHypothesis_iff_every_vanishing_cell_closes :
    RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z → CellCloses (quarterTurn z) := by
  rw [riemannHypothesis_iff_every_vanishing_has_a_forward_leg]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [the_old_forward_leg_is_the_orbit_being_one_point hz, the_cell_closes_iff_the_orbit_is_one_point]

/-! ## §3 — the reading at a node, and carry-not-erasure -/

/-- **F — at a vanishing the reading sends both ends of the orbit to one value.** -/
theorem the_reading_at_a_vanishing_is_constant {z : ℂ} (hz : Vanishing z) (w w' : binaryOrbit z) :
    ret z w = ret z w' := by
  haveI := ((positiveNothing_iff _).mp (the_vanishings_reading_is_positive_nothing hz)).2
  exact Subsingleton.elim _ _

/-- **F — THE READING CARRIES THE ENDS EXACTLY WHEN THE CELL CLOSES.** -/
theorem the_reading_carries_iff_the_cell_closes {z : ℂ} (hz : Vanishing z) :
    Function.Injective (ret z) ↔ CellCloses (quarterTurn z) := by
  rw [the_cell_closes_iff_the_orbit_is_one_point]
  constructor
  · intro hinj
    exact ⟨fun a b => hinj (the_reading_at_a_vanishing_is_constant hz a b)⟩
  · intro hs a b _
    exact Subsingleton.elim a b

/-- **F — A RETURN THAT CARRIES INTO THE AMBIENT CLOSES THE CELL.** If the reading at a vanishing is a
return whose only sink is the reading's own carrier, positive Nothing, then it is injective, and the cell
closes. -/
theorem a_carrying_return_closes_the_cell {z : ℂ} (hz : Vanishing z)
    (E : RET.Neuro.PlasticRegisterIsForced.Sink (ret z)) (hE : E.Carrier = readingCarrier z) :
    CellCloses (quarterTurn z) := by
  have hs : Subsingleton E.Carrier := by
    rw [hE]; exact ((positiveNothing_iff _).mp (the_vanishings_reading_is_positive_nothing hz)).2
  exact (the_reading_carries_iff_the_cell_closes hz).mp
    (RET.Neuro.PlasticRegisterIsForced.sink_subsingleton_forces_injective E hs)

/-- **F — and when the cell closes, the reading is such a return.** -/
theorem the_closed_cell_returns_into_the_ambient {z : ℂ} (hz : Vanishing z)
    (hc : CellCloses (quarterTurn z)) :
    ∃ E : RET.Neuro.PlasticRegisterIsForced.Sink (ret z), E.Carrier = readingCarrier z := by
  haveI := (the_cell_closes_iff_the_orbit_is_one_point z).mp hc
  exact ⟨⟨readingCarrier z, ret z, fun _ _ => ⟨z, Or.inl rfl⟩, fun _ => Subsingleton.elim _ _⟩, rfl⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the forced reading is a cell on the exponent ruler.**

(i) Its forward end is `Re (s/2)` and its return end `Re (½ − s/2)`; the poles' exchange swaps them, and
their difference is the coupling's radial coordinate; it closes exactly at the exchange's fixed point,
exactly at the weld.
(ii) At a vanishing the values close; the cell closes exactly when the binary orbit is one point, which is
what the shipped forward leg unfolds to; and every vanishing's cell closes exactly when
`RiemannHypothesis` holds.
(iii) At a vanishing the reading is constant on the orbit; it carries the ends exactly when the cell
closes; a return carrying into the ambient closes the cell, and a closed cell's reading is one. -/
theorem the_forced_reading_is_a_cell_on_the_exponent_ruler :
    (∀ s : ℂ, retEnd s = 1 / 2 - fwdEnd s ∧ fwdEnd s - retEnd s = radialDisp s ∧
      (CellCloses s ↔ fwdEnd s = 1 / 4) ∧ (CellCloses s ↔ s.re = 1 / 2)) ∧
    (∀ z : ℂ, Vanishing z →
      legReading (1 / 2 - quarterTurn z / 2) = -legReading (quarterTurn z / 2) ∧
      (CellCloses (quarterTurn z) ↔ Subsingleton (binaryOrbit z)) ∧
      ((∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
        Subsingleton (binaryOrbit z))) ∧
    (RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z → CellCloses (quarterTurn z)) ∧
    (∀ z : ℂ, Vanishing z →
      (Function.Injective (ret z) ↔ CellCloses (quarterTurn z)) ∧
      ((∃ E : RET.Neuro.PlasticRegisterIsForced.Sink (ret z), E.Carrier = readingCarrier z) ↔
        CellCloses (quarterTurn z))) :=
  ⟨fun s => ⟨(the_exchange_swaps_the_ends s).1, the_ends_differ_by_the_radial s,
     (the_cell_closes_iff s).1, (the_cell_closes_iff s).2.2⟩,
   fun z hz => ⟨at_a_vanishing_the_values_close hz, the_cell_closes_iff_the_orbit_is_one_point z,
     the_old_forward_leg_is_the_orbit_being_one_point hz⟩,
   riemannHypothesis_iff_every_vanishing_cell_closes,
   fun z hz => ⟨the_reading_carries_iff_the_cell_closes hz,
     ⟨fun ⟨E, hE⟩ => a_carrying_return_closes_the_cell hz E hE,
      the_closed_cell_returns_into_the_ambient hz⟩⟩⟩

/-! ## Axiom footprint -/

#print axioms the_exchange_swaps_the_ends
#print axioms the_ends_differ_by_the_radial
#print axioms the_cell_closes_iff
#print axioms at_a_vanishing_the_values_close
#print axioms the_cell_closes_iff_the_orbit_is_one_point
#print axioms the_old_forward_leg_is_the_orbit_being_one_point
#print axioms riemannHypothesis_iff_every_vanishing_cell_closes
#print axioms the_reading_at_a_vanishing_is_constant
#print axioms the_reading_carries_iff_the_cell_closes
#print axioms a_carrying_return_closes_the_cell
#print axioms the_closed_cell_returns_into_the_ambient
#print axioms the_forced_reading_is_a_cell_on_the_exponent_ruler

end RET.Convergence.TheForcedReadingIsACellOnTheExponentRuler
