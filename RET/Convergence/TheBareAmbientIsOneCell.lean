/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBareAmbientIsOneCell — the maps out of the arrow's source into any carrier number exactly one; so
  the depth-zero cell count is one, the depth-zero level is forced to be `0`, and the running law's
  baseline is `universalK` over that one cell

## §1 — one cell

The arrow's source is the refuted privative conception, the empty type (`PriorityFromInitiality`). For any carrier `γ` there is exactly
one map `Source → γ` (`initialMap_unique`), so `Nat.card (Source → γ) = 1` (`bare_ambient_nat_card`) and,
for finite `γ`, `Fintype.card (Source → γ) = 1` (`bare_ambient_one_cell`). At `γ = Sink` this is
Nothing's own carrier, `Source → Sink`, one cell (`nothing_is_one_cell`).

## §2 — the baseline is forced

The cell count at level `n` is `cardyEntropy c n = exp (cardyExponentCoeff c · √n)`
(`NFactorCardyEInvariant`). At the tower's ν order (`eInvariantOrder ν = 24`, coefficient `4π`) a level
`n ≥ 0` has cell count equal to the one cell exactly when `n = 0` (`baseline_level_forced`), and in the
`√n`-coordinate `s`, `exp (4π s) = card (Source → Sink)` exactly when `s = 0` (`baseline_forced`); no sign
hypothesis on `s` is needed.

## §3 — the running law at the baseline

For every depth-zero coordinate `s` and depth `d`,
`lambdaOfDepth s d = universalK / exp (4π s) · exp (−2 d log φ)` (`lambda_cell_count`): the ambient's
content over the depth-zero cell count, times the doubling factor. At the forced baseline `s = 0` the
denominator is the one cell (`lambda_baseline`), and the factor is `φ^(−2d)` (`lambda_baseline_rpow`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.LambdaDepthRunning
import RET.Philosophy.PriorityFromInitiality
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheBareAmbientIsOneCell

universe u

open Real
open RET.Philosophy.PriorityFromInitiality (Source Sink initialMap initialMap_unique)
open RET.Convergence.NFactorCardyEInvariant
  (cardyExponentCoeff cardyEntropy cardyExponentCoeff_24 central_charge_eq_eInvariantOrder_nu)
open RET.Convergence.EInvariantAddCircle (eInvariantOrder)
open RET.Architecture.HopfTowerDecomposition (HopfLevel)
open RET.Convergence.UnisonAndNDepth (phi depthRate)
open RET.Convergence.LambdaDepthRunning
  (lambdaOfDepth baseline_ambient four_pi_depthRate phi_pos)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)

/-! ## §1 — one cell -/

/-- **F — the maps out of the source into any carrier number one.** -/
theorem bare_ambient_nat_card (γ : Type u) : Nat.card (Source.{u} → γ) = 1 := by
  haveI : Unique (Source.{u} → γ) := ⟨⟨initialMap γ⟩, fun f => Subsingleton.elim _ _⟩
  exact Nat.card_unique

/-- **F — THE BARE AMBIENT IS ONE CELL**, for every finite carrier. -/
theorem bare_ambient_one_cell (γ : Type u) [Fintype γ] : Fintype.card (Source.{u} → γ) = 1 := by
  rw [← Nat.card_eq_fintype_card, bare_ambient_nat_card]

/-- **F — Nothing's carrier `Source → Sink` is one cell.** -/
theorem nothing_is_one_cell : Fintype.card (Source.{u} → Sink.{u}) = 1 :=
  bare_ambient_one_cell Sink.{u}

/-! ## §2 — the baseline is forced -/

/-- **F — THE BASELINE IS FORCED.** `exp (4π s)` is the one cell exactly when `s = 0`. -/
theorem baseline_forced (s : ℝ) :
    Real.exp (4 * π * s) = (Fintype.card (Source.{u} → Sink.{u}) : ℝ) ↔ s = 0 := by
  rw [nothing_is_one_cell, Nat.cast_one, Real.exp_eq_one_iff]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by positivity)
    · exact h
  · rintro rfl; ring

/-- **F — in the level coordinate**: at the tower's ν order, a level `n ≥ 0` has cell count
`cardyEntropy` equal to the one cell exactly when `n = 0`. -/
theorem baseline_level_forced {n : ℝ} (hn : 0 ≤ n) :
    cardyEntropy (eInvariantOrder HopfLevel.Nu : ℝ) n
      = (Fintype.card (Source.{u} → Sink.{u}) : ℝ) ↔ n = 0 := by
  rw [cardyEntropy, ← central_charge_eq_eInvariantOrder_nu, cardyExponentCoeff_24,
    baseline_forced, Real.sqrt_eq_zero hn]

/-! ## §3 — the running law at the baseline -/

/-- **F — the running law is the ambient's content over the depth-zero cell count, times the
doubling factor.** -/
theorem lambda_cell_count (s d : ℝ) :
    lambdaOfDepth s d = universalK / Real.exp (4 * π * s) * Real.exp (-(2 * d * Real.log phi)) := by
  unfold lambdaOfDepth
  have harg : -(4 * π * (s + d * depthRate)) = -(4 * π * s) + -(2 * d * Real.log phi) := by
    linear_combination (-d) * four_pi_depthRate
  rw [harg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  ring

/-- **F — AT THE FORCED BASELINE THE DENOMINATOR IS THE ONE CELL.** -/
theorem lambda_baseline (d : ℝ) :
    lambdaOfDepth 0 d
      = universalK / (Fintype.card (Source.{u} → Sink.{u}) : ℝ) *
          Real.exp (-(2 * d * Real.log phi)) := by
  rw [lambda_cell_count, mul_zero, Real.exp_zero, nothing_is_one_cell, Nat.cast_one]

/-- **F — and the doubling factor is `φ^(−2d)`.** -/
theorem lambda_baseline_rpow (d : ℝ) :
    lambdaOfDepth 0 d
      = universalK / (Fintype.card (Source.{u} → Sink.{u}) : ℝ) * phi ^ (-(2 * d)) := by
  rw [lambda_baseline, Real.rpow_def_of_pos phi_pos]
  congr 2
  ring

/-- **F — it agrees with the shipped `baseline_ambient`.** -/
theorem lambda_baseline_agrees (d : ℝ) :
    universalK / (Fintype.card (Source.{u} → Sink.{u}) : ℝ) * Real.exp (-(2 * d * Real.log phi))
      = 12 * π * Real.exp (-(2 * d * Real.log phi)) := by
  rw [← lambda_baseline, baseline_ambient]

/-! ## §4 — capstone -/

/-- **F (capstone) — the bare ambient is one cell.**

(i) For every carrier the maps out of the source number one; Nothing's carrier is one cell.
(ii) `exp (4π s)` is that one cell exactly when `s = 0`, and at the ν order a level `n ≥ 0` has cell count
one exactly when `n = 0`.
(iii) For every `s, d`, the running law is `universalK / exp (4π s) · exp (−2 d log φ)`; at `s = 0` it
is `universalK` over the one cell times `φ^(−2d)`. -/
theorem the_bare_ambient_is_one_cell :
    (∀ γ : Type u, Nat.card (Source.{u} → γ) = 1) ∧
    Fintype.card (Source.{u} → Sink.{u}) = 1 ∧
    (∀ s : ℝ, Real.exp (4 * π * s) = (Fintype.card (Source.{u} → Sink.{u}) : ℝ) ↔ s = 0) ∧
    (∀ n : ℝ, 0 ≤ n → (cardyEntropy (eInvariantOrder HopfLevel.Nu : ℝ) n
      = (Fintype.card (Source.{u} → Sink.{u}) : ℝ) ↔ n = 0)) ∧
    (∀ s d : ℝ, lambdaOfDepth s d
      = universalK / Real.exp (4 * π * s) * Real.exp (-(2 * d * Real.log phi))) ∧
    (∀ d : ℝ, lambdaOfDepth 0 d
      = universalK / (Fintype.card (Source.{u} → Sink.{u}) : ℝ) * phi ^ (-(2 * d))) :=
  ⟨bare_ambient_nat_card, nothing_is_one_cell, baseline_forced,
   fun _ hn => baseline_level_forced hn, lambda_cell_count, lambda_baseline_rpow⟩

/-! ## Axiom footprint -/

#print axioms bare_ambient_nat_card
#print axioms bare_ambient_one_cell
#print axioms nothing_is_one_cell
#print axioms baseline_forced
#print axioms baseline_level_forced
#print axioms lambda_cell_count
#print axioms lambda_baseline
#print axioms lambda_baseline_rpow
#print axioms lambda_baseline_agrees
#print axioms the_bare_ambient_is_one_cell

end RET.Convergence.TheBareAmbientIsOneCell
