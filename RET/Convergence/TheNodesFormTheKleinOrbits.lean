/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNodesFormTheKleinOrbits — the whole's reading commutes with conjugation, natively through its real heat
  trace; so the quarter-turned reading's nodes are carried to nodes by the Klein four-group
  `{id, z ↦ −z, z ↦ z̄, z ↦ −z̄}`, and a node is fixed by conjugation exactly when it is real (on the weld)

## §1 — conjugation passes through the reading

The heat trace with its two ends removed is real at every scale (`endsRemoved_conj`), so its Mellin reading
commutes with conjugation (`mellin_conj_of_real`), and so does the whole's reading
(`spectralPoleReading_conj`): `Λ(s̄) = conj Λ(s)` for `s ≠ 0, 1`.

## §2 — the Klein action on the quarter-turned nodes

`Ξ(−z̄) = conj Ξ(z)` (`Ξ_neg_conj`) and, with evenness, `Ξ(z̄) = conj Ξ(z)` (`Ξ_conj`). So the four maps
`z, −z, z̄, −z̄` carry nodes to nodes (`the_klein_group_carries_nodes_to_nodes`). A node is fixed by
conjugation exactly when it is real, i.e. on the weld (`a_node_is_fixed_by_conjugation_iff_on_the_weld`); an
off-weld node off the imaginary axis has a free orbit of four (`an_off_weld_node_has_a_free_orbit`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal

open Complex MeasureTheory

set_option linter.unusedVariables false

namespace RET.Convergence.TheNodesFormTheKleinOrbits

open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading spectralPoleReading_eq_ends)
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (endsRemoved)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn Ξ Ξ_is_even the_weld_is_the_real_line)

/-! ## §1 — conjugation passes through the reading -/

theorem endsRemoved_conj (x : ℝ) : (starRingEnd ℂ) (endsRemoved x) = endsRemoved x := by
  unfold endsRemoved
  simp only [Set.indicator_apply, map_add]
  split_ifs <;> simp [Complex.conj_ofReal]

theorem cpow_conj_of_pos {t : ℝ} (ht : 0 < t) (n : ℂ) :
    (starRingEnd ℂ) ((t : ℂ) ^ n) = (t : ℂ) ^ ((starRingEnd ℂ) n) := by
  have harg : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

/-- **F — a real reading's Mellin transform commutes with conjugation.** -/
theorem mellin_conj_of_real {f : ℝ → ℂ} (hf : ∀ x, (starRingEnd ℂ) (f x) = f x) (w : ℂ) :
    mellin f ((starRingEnd ℂ) w) = (starRingEnd ℂ) (mellin f w) := by
  unfold mellin
  have h := integral_conj (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun t : ℝ => (t : ℂ) ^ (w - 1) • f t)
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [smul_eq_mul, map_mul, hf]
  rw [cpow_conj_of_pos ht, map_sub, map_one]

/-- **F — THE WHOLE'S READING COMMUTES WITH CONJUGATION.** -/
theorem spectralPoleReading_conj {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    spectralPoleReading ((starRingEnd ℂ) s) = (starRingEnd ℂ) (spectralPoleReading s) := by
  have hc0 : (starRingEnd ℂ) s ≠ 0 := by rwa [map_ne_zero]
  have hc1 : (starRingEnd ℂ) s ≠ 1 := by
    intro h; apply hs1; have := congrArg (starRingEnd ℂ) h; simpa using this
  rw [spectralPoleReading_eq_ends hc0 hc1, spectralPoleReading_eq_ends hs0 hs1]
  have h2 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) := by
    rw [map_div₀, map_ofNat]
  rw [h2, mellin_conj_of_real endsRemoved_conj]
  simp only [map_sub, map_div₀, map_one, map_ofNat]

/-! ## §2 — the Klein action on the quarter-turned nodes -/

theorem quarterTurn_neg_conj (z : ℂ) :
    quarterTurn (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (quarterTurn z) := by
  unfold quarterTurn; simp [map_add, map_mul, map_ofNat]

/-- **F — `Ξ(−z̄) = conj Ξ(z)`.** -/
theorem Ξ_neg_conj (z : ℂ) (h0 : quarterTurn z ≠ 0) (h1 : quarterTurn z ≠ 1) :
    Ξ (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (Ξ z) := by
  unfold Ξ; rw [quarterTurn_neg_conj, spectralPoleReading_conj h0 h1]

theorem quarterTurn_conj_ne {z : ℂ} {c : ℂ} (hc : c = 0 ∨ c = 1) (h : quarterTurn z ≠ c) :
    quarterTurn (-(starRingEnd ℂ) z) ≠ c := by
  rw [quarterTurn_neg_conj]
  intro e; apply h
  have := congrArg (starRingEnd ℂ) e
  rcases hc with rfl | rfl <;> simpa using this

/-- **F — `Ξ(z̄) = conj Ξ(z)`.** -/
theorem Ξ_conj (z : ℂ) (h0 : quarterTurn z ≠ 0) (h1 : quarterTurn z ≠ 1) :
    Ξ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Ξ z) := by
  have e := Ξ_is_even (-(starRingEnd ℂ) z) (quarterTurn_conj_ne (Or.inl rfl) h0)
    (quarterTurn_conj_ne (Or.inr rfl) h1)
  rw [neg_neg] at e
  rw [e, Ξ_neg_conj z h0 h1]

/-- **F — THE KLEIN GROUP CARRIES NODES TO NODES.** -/
theorem the_klein_group_carries_nodes_to_nodes (z : ℂ) (h0 : quarterTurn z ≠ 0)
    (h1 : quarterTurn z ≠ 1) (hz : Ξ z = 0) :
    Ξ (-z) = 0 ∧ Ξ ((starRingEnd ℂ) z) = 0 ∧ Ξ (-(starRingEnd ℂ) z) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ξ_is_even z h0 h1, hz]
  · rw [Ξ_conj z h0 h1, hz, map_zero]
  · rw [Ξ_neg_conj z h0 h1, hz, map_zero]

/-- **F — a node is fixed by conjugation exactly when it is on the weld.** -/
theorem a_node_is_fixed_by_conjugation_iff_on_the_weld (z : ℂ) :
    (starRingEnd ℂ) z = z ↔ (quarterTurn z).re = 1 / 2 := by
  rw [the_weld_is_the_real_line, Complex.conj_eq_iff_im]

/-- **F — an off-weld node off the imaginary axis has a free orbit of four.** -/
theorem an_off_weld_node_has_a_free_orbit (z : ℂ) (him : z.im ≠ 0) (hre : z.re ≠ 0) :
    z ≠ -z ∧ z ≠ (starRingEnd ℂ) z ∧ z ≠ -(starRingEnd ℂ) z ∧
      -z ≠ (starRingEnd ℂ) z ∧ -z ≠ -(starRingEnd ℂ) z ∧
      (starRingEnd ℂ) z ≠ -(starRingEnd ℂ) z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first
    | (have := congrArg Complex.re h; simp at this; exact hre (by linarith))
    | (have := congrArg Complex.im h; simp at this; exact him (by linarith))

#print axioms spectralPoleReading_conj
#print axioms Ξ_conj
#print axioms the_klein_group_carries_nodes_to_nodes
#print axioms a_node_is_fixed_by_conjugation_iff_on_the_weld
#print axioms an_off_weld_node_has_a_free_orbit

end RET.Convergence.TheNodesFormTheKleinOrbits
