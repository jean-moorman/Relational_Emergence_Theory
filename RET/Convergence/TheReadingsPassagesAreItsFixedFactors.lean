/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReadingsPassagesAreItsFixedFactors — a realized content at positive height that the reading
  closes gives a zero of `heatSquare 0` whose factor the ends' exchange fixes, and every factor the
  exchange fixes comes from such a content

## §1 — the reading's passages

`ReadingPassage`: heights `t > 0` at which the realized content `(0, t)`, the point `½ + i t`, is a node
content (`TheWholeFamilyCarryRealization.NodeContent`). At such a height the forward leg's reading has
no real part (`passage_is_a_closure`).

## §2 — passages and fixed factors

The realized point at height `t` is the quarter turn of `t` (`realize_eq_quarterTurn`). A passage at
height `t` gives the zero `t²` of `heatSquare 0`, and the exchange fixes its factor
(`passage_gives_a_fixed_factor`). Conversely every member of `fixedIndex` has a positive square root
`t` at which `(0, t)` is a node content (`fixed_factor_has_a_passage`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheReadingsProductSplitsAtTheExchange
import RET.Convergence.TheWholeFamilyCarryRealization
import Mathlib

namespace RET.Convergence.TheReadingsPassagesAreItsFixedFactors

open Complex
open RET.Convergence.TheHeatFamilyIsAProduct (heatSquare heatSquare_sq)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily_zero_node_iff)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.TheReadingsProductSplitsAtTheExchange (FactorIsFixed factorIsFixed_iff fixedIndex
  heatSquare_eq_zero_of_index)
open RET.Convergence.TheWholeFamilyCarryRealization (realize realize_ne_zero realize_ne_one NodeContent
  forwardExponent a_content_is_a_node_iff)
open RET.Convergence.TheTotalIsThePassage (legReading)
open RET.Convergence.EntireOfOrderLessThanOneIsAProduct (zeroIndex.point_ne_zero)

/-! ## §1 — the reading's passages -/

/-- The reading's passages: realized contents at positive height that the reading closes. -/
def ReadingPassage : Type := {t : ℝ // 0 < t ∧ NodeContent (0, t)}

theorem passage_is_a_closure (c : ReadingPassage) :
    (legReading (forwardExponent (0, c.1))).re = 0 :=
  (a_content_is_a_node_iff _).mp c.2.2

/-! ## §2 — passages and fixed factors -/

theorem realize_eq_quarterTurn (n : ℕ) (t : ℝ) : (realize (n, t)).2 = quarterTurn (t : ℂ) := by
  rw [RET.Convergence.TheWholeFamilyCarryRealization.realize_point]
  simp only [quarterTurn]
  ring

/-- A node content at height `t` is a zero of `heatSquare 0` at `t²`. -/
theorem heatSquare_zero_of_nodeContent {t : ℝ} (h : NodeContent (0, t)) :
    heatSquare 0 ((t : ℂ) ^ 2) = 0 := by
  rw [heatSquare_sq]
  refine (heatFamily_zero_node_iff _).mpr ?_
  rw [← realize_eq_quarterTurn 0 t]
  exact ⟨realize_ne_zero _, realize_ne_one _, h⟩

theorem passage_gives_a_fixed_factor (c : ReadingPassage) :
    heatSquare 0 ((c.1 : ℂ) ^ 2) = 0 ∧ FactorIsFixed ((c.1 : ℂ) ^ 2) := by
  refine ⟨heatSquare_zero_of_nodeContent c.2.2, (factorIsFixed_iff _).mpr ⟨?_, ?_⟩⟩
  · simp [sq]
  · simp only [sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_self_nonneg _

theorem fixed_factor_has_a_passage (i : fixedIndex) :
    ∃ t : ℝ, 0 < t ∧ (t : ℂ) ^ 2 = i.1.point ∧ NodeContent (0, t) := by
  obtain ⟨him, hre⟩ := (factorIsFixed_iff _).mp i.2
  have hne := i.1.point_ne_zero
  have hpos : 0 < i.1.point.re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him) hne
  set t := Real.sqrt i.1.point.re
  have ht : 0 < t := Real.sqrt_pos.mpr hpos
  have hsq : (t : ℂ) ^ 2 = i.1.point := by
    apply Complex.ext
    · simp only [sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact Real.mul_self_sqrt hpos.le
    · simp [sq, him]
  refine ⟨t, ht, hsq, ?_⟩
  have h0 : heatSquare 0 ((t : ℂ) ^ 2) = 0 := by rw [hsq]; exact heatSquare_eq_zero_of_index i.1
  rw [heatSquare_sq, heatFamily_zero_node_iff, ← realize_eq_quarterTurn 0 t] at h0
  exact h0.2.2

/-! ## §3 — capstone -/

/-- **Capstone — the reading's passages are its fixed factors.** A passage closes its content: the
forward leg's reading has no real part. A passage at height `t` gives the zero `t²` of `heatSquare 0`,
with its factor fixed by the exchange; and every factor the exchange fixes has a positive square root
that is a passage's height. -/
theorem the_readings_passages_are_its_fixed_factors :
    (∀ c : ReadingPassage, (legReading (forwardExponent (0, c.1))).re = 0) ∧
    (∀ c : ReadingPassage, heatSquare 0 ((c.1 : ℂ) ^ 2) = 0 ∧ FactorIsFixed ((c.1 : ℂ) ^ 2)) ∧
    (∀ i : fixedIndex, ∃ t : ℝ, 0 < t ∧ (t : ℂ) ^ 2 = i.1.point ∧ NodeContent (0, t)) :=
  ⟨passage_is_a_closure, passage_gives_a_fixed_factor, fixed_factor_has_a_passage⟩

/-! ## Axiom footprint -/

#print axioms passage_is_a_closure
#print axioms passage_gives_a_fixed_factor
#print axioms fixed_factor_has_a_passage
#print axioms the_readings_passages_are_its_fixed_factors

end RET.Convergence.TheReadingsPassagesAreItsFixedFactors
