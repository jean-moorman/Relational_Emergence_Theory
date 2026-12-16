/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheQuarterTurnReadsTheWeldAsTheReal — the quarter-turn, the radial pair's mediator in the phase
  register, exchanges the radial and isometric registers; read through it, the weld is the real line,
  the whole's reading there is real, the exchange is evenness, and the closure is that every node of the
  quarter-turned reading is real — which gives Mathlib's `RiemannHypothesis`

## §1 — the quarter-turn exchanges the registers

`quarterTurn z := ½ + i z`. Its radial displacement is `−Im z` and its isometric coordinate `Re z`
(`the_quarter_turn_exchanges_the_registers`): the radial and isometric registers trade places, the
mediator `i` (`MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn`) acting between them. The weld is
the real line (`the_weld_is_the_real_line`).

## §2 — the quarter-turned reading

`Ξ z := spectralPoleReading (quarterTurn z)`. On the real line it is real (`Ξ_is_real_on_the_real`, from
`TheWeldReadingIsTheCosineTransform.the_weld_reading_is_real`) — the cosine transform of the even real weld
kernel — and the exchange `s ↦ 1 − s` is `z ↦ −z` (`Ξ_is_even`).

## §3 — the closure is the real nodes

Every node of `Ξ` is real exactly when every node of the whole's reading is on the weld
(`the_closure_is_the_real_nodes`), and then Mathlib's `RiemannHypothesis` holds
(`riemannHypothesis_of_the_real_nodes`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheWeldReadingIsTheCosineTransform
import RET.Convergence.MutualForcingNoSelfMediation

open Complex

set_option linter.unusedVariables false

namespace RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal

open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading
  spectralPoleReading_one_sub spectralPoleReading_eq_completedRiemannZeta)

/-! ## §1 — the quarter-turn exchanges the registers -/

/-- The content at quarter-turned displacement `z` from the weld. -/
noncomputable def quarterTurn (z : ℂ) : ℂ := 1 / 2 + I * z

/-- **F — THE QUARTER-TURN EXCHANGES THE REGISTERS.** -/
theorem the_quarter_turn_exchanges_the_registers (z : ℂ) :
    (quarterTurn z).re - 1 / 2 = -z.im ∧ (quarterTurn z).im = z.re := by
  unfold quarterTurn; constructor <;> simp

/-- **F — the mediator is the quarter-turn** (re-exported). -/
theorem the_mediator_is_the_quarter_turn :
    Complex.exp ((Real.pi / 2 : ℝ) * I) = I :=
  RET.Convergence.MutualForcingNoSelfMediation.radial_mediator_is_quarter_turn

/-- **F — through the quarter-turn the weld is the real line.** -/
theorem the_weld_is_the_real_line (z : ℂ) : (quarterTurn z).re = 1 / 2 ↔ z.im = 0 := by
  have := (the_quarter_turn_exchanges_the_registers z).1
  constructor <;> intro h <;> linarith

theorem quarterTurn_inverse (s : ℂ) : quarterTurn (-I * (s - 1 / 2)) = s := by
  unfold quarterTurn; ring_nf; simp [Complex.I_sq]

/-! ## §2 — the quarter-turned reading -/

/-- The whole's reading through the quarter-turn. -/
noncomputable def Ξ (z : ℂ) : ℂ := spectralPoleReading (quarterTurn z)

/-- **F — the quarter-turned reading is real on the real line.** -/
theorem Ξ_is_real_on_the_real (t : ℝ) : (Ξ t).im = 0 := by
  unfold Ξ quarterTurn
  rw [mul_comm]
  exact RET.Convergence.TheWeldReadingIsTheCosineTransform.the_weld_reading_is_real t

/-- **F — the exchange is evenness.** `1 − quarterTurn z = quarterTurn (−z)`. -/
theorem Ξ_is_even (z : ℂ) (h0 : quarterTurn z ≠ 0) (h1 : quarterTurn z ≠ 1) : Ξ (-z) = Ξ z := by
  unfold Ξ
  have : quarterTurn (-z) = 1 - quarterTurn z := by unfold quarterTurn; ring
  rw [this, spectralPoleReading_one_sub h0 h1]

/-! ## §3 — the closure is the real nodes -/

/-- **F — THE CLOSURE IS THE REAL NODES.** Every node of the quarter-turned reading is real exactly when
every node of the whole's reading is on the weld. -/
theorem the_closure_is_the_real_nodes :
    (∀ z : ℂ, quarterTurn z ≠ 0 → quarterTurn z ≠ 1 → Ξ z = 0 → z.im = 0) ↔
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → spectralPoleReading s = 0 → s.re = 1 / 2) := by
  constructor
  · intro h s hs0 hs1 hs
    have hq := quarterTurn_inverse s
    have := h (-I * (s - 1 / 2)) (by rw [hq]; exact hs0) (by rw [hq]; exact hs1)
      (by unfold Ξ; rw [hq]; exact hs)
    rw [← hq]; exact (the_weld_is_the_real_line _).mpr this
  · intro h z h0 h1 hz
    exact (the_weld_is_the_real_line z).mp (h _ h0 h1 hz)

/-- **F — the real nodes give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_the_real_nodes
    (h : ∀ z : ℂ, quarterTurn z ≠ 0 → quarterTurn z ≠ 1 → Ξ z = 0 → z.im = 0) :
    RiemannHypothesis := by
  have hw := the_closure_is_the_real_nodes.mp h
  intro s hs htriv hs1
  by_cases hs0 : s = 0
  · subst hs0; rw [riemannZeta_zero] at hs; norm_num at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hs
  rcases hs with hΛ | hΓ
  · apply hw s hs0 hs1
    rw [spectralPoleReading_eq_completedRiemannZeta hs0 hs1]; exact hΛ
  · obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hΓ
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn; exact absurd hn hs0
    · exfalso; apply htriv
      refine ⟨n - 1, ?_⟩
      rw [hn]
      have : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
        rw [Nat.cast_sub hpos, Nat.cast_one]; ring
      rw [this]; ring

#print axioms the_quarter_turn_exchanges_the_registers
#print axioms Ξ_is_real_on_the_real
#print axioms Ξ_is_even
#print axioms the_closure_is_the_real_nodes
#print axioms riemannHypothesis_of_the_real_nodes

end RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
