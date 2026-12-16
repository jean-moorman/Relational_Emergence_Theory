/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDisplacementsAreTheFreeMassLessTheDeposits — the self-relation-free orientation read on the carry's
  displacements is its reading of the line at its own scale less the bedrock and the deposits; the two
  remainders of the free balance's decomposition together are the bedrock's exchange term, the deposits
  and half the free mass; and if both free readings sit at the weld, the free balance does, the drift does,
  and Mathlib's `RiemannHypothesis` holds

## §1 — the free mass

`freeMass D := D · ∑_{d ≤ D} μ(d)/d`, the self-relation-free orientation's reading of the line at scale `D`.

## §2 — the displacements, and the remainders

Each `D/n` is its carried part `⌊D/n⌋` plus its residue. The free orientation lands the carried parts on
the bedrock (`the_free_orientation_against_the_covers_is_the_bedrock`), and each residue is a deposit `½`
plus a displacement. Hence `S D = freeMass D − 1 − M D / 2`
(`the_displacements_are_the_free_mass_less_the_deposits`). With the decomposition
`M = 2 + 2S + 4C + 4T − 4e^{−π/D²}` this gives `C D + T D = e^{−π/D²} + M D / 2 − freeMass D / 2`
(`the_remainders_are_exchange_partners`).

## §3 — the two free readings at the weld

`TheFreeReadingsSitAtTheWeld`: for every `ε > 0`, both `S` and `freeMass` are `O(D^{½+ε})`. It implies
the free balance at the weld (`freeBalanceAtTheWeld_of_the_free_readings`), the drift at the weld
(`driftDepth_le_half_of_the_free_readings`), and `RiemannHypothesis`
(`riemannHypothesis_of_the_free_readings`). This module does not prove `TheFreeReadingsSitAtTheWeld`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements
import RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis
import RET.Convergence.TheDriftReturnsToTheWeld
import Mathlib

namespace RET.Convergence.TheDisplacementsAreTheFreeMassLessTheDeposits

open Finset
open RET.Convergence.TheFreeBalanceSplitsAtItsWeld (muR)
open RET.Convergence.TheDriftReturnsToTheWeld (M)
open RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements (S C T)

/-! ## §1 — the free mass -/

/-- The **free mass**: the self-relation-free orientation's reading of the line at scale `D`. -/
noncomputable def freeMass (D : ℕ) : ℝ := (D : ℝ) * ∑ d ∈ Finset.Ioc 0 D, muR d / d

/-! ## §2 — the displacements, and the remainders -/

/-- The carried part of `D/n` is `D / n` in `ℕ`. -/
theorem floor_div_eq (D n : ℕ) : ⌊(D : ℝ) / n⌋ = ((D / n : ℕ) : ℤ) := by
  rw [← Nat.floor_div_eq_div (K := ℝ), Int.natCast_floor_eq_floor (by positivity)]

/-- The free orientation lands the carried parts on the bedrock, read in `ℝ`. -/
theorem carried_parts_on_the_bedrock {D : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ Ioc 0 D, muR n * ((D / n : ℕ) : ℝ) = 1 := by
  have h := RET.Convergence.TheDriftReturnsToTheWeld.the_free_orientation_against_the_covers_is_the_bedrock hD
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h'
  exact h'

/-- **F — the displacements are the free mass less the deposits**: `S D = freeMass D − 1 − M D / 2`. -/
theorem the_displacements_are_the_free_mass_less_the_deposits {D : ℕ} (hD : 1 ≤ D) :
    S D = freeMass D - 1 - ((M D : ℤ) : ℝ) / 2 := by
  have hterm : ∀ n ∈ Ioc 0 D,
      muR n * RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements.displacement
        ((D : ℝ) / n) = (D : ℝ) * (muR n / n) - muR n * ((D / n : ℕ) : ℝ) - muR n * (1 / 2) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by have := (mem_Ioc.mp hn).1; positivity
    unfold RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements.displacement
      RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements.displacementOf
    rw [Int.fract, floor_div_eq, Int.cast_natCast]
    field_simp
  unfold S
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    carried_parts_on_the_bedrock hD,
    RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements.the_deposits_give_half_the_free_balance]
  rfl

/-- **F — the remainders are exchange partners**:
`C D + T D = e^{−π/D²} + M D / 2 − freeMass D / 2`. -/
theorem the_remainders_are_exchange_partners {D : ℕ} (hD : 1 ≤ D) :
    C D + T D = Real.exp (-Real.pi * (1 / (D : ℝ) ^ 2)) + ((M D : ℤ) : ℝ) / 2 - freeMass D / 2 := by
  have h1 := the_displacements_are_the_free_mass_less_the_deposits hD
  have h2 :=
    RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements.the_free_balance_is_the_orientation_on_the_displacements
      hD
  linear_combination (-1 / 2 : ℝ) * h1 - (1 / 4 : ℝ) * h2

/-! ## §3 — the two free readings at the weld -/

/-- **The statement**: for every `ε > 0`, both free readings are `O(D^{½+ε})`. Not proved here. -/
def TheFreeReadingsSitAtTheWeld : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ D : ℕ, 1 ≤ D →
    |S D| ≤ K * (D : ℝ) ^ (1 / 2 + ε) ∧ |freeMass D| ≤ K * (D : ℝ) ^ (1 / 2 + ε)

/-- **F — the free readings at the weld put the free balance at the weld.** -/
theorem freeBalanceAtTheWeld_of_the_free_readings (h : TheFreeReadingsSitAtTheWeld) :
    RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis.FreeBalanceAtTheWeld := by
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨4 * K + 2, fun N hN => ?_⟩
  obtain ⟨hS, hF⟩ := hK N hN
  have hM : ((M N : ℤ) : ℝ) = 2 * freeMass N - 2 - 2 * S N := by
    have := the_displacements_are_the_free_mass_less_the_deposits hN
    linarith
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 + ε) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  rw [hM, abs_le]
  obtain ⟨hS1, hS2⟩ := abs_le.mp hS
  obtain ⟨hF1, hF2⟩ := abs_le.mp hF
  constructor <;> linarith

/-- **F — the free readings at the weld put the drift at the weld.** -/
theorem driftDepth_le_half_of_the_free_readings (h : TheFreeReadingsSitAtTheWeld) :
    RET.Convergence.TheDriftReturnsToTheWeld.driftDepth ≤ 1 / 2 :=
  RET.Convergence.TheDriftReturnsToTheWeld.the_drift_is_at_the_weld_iff_the_free_balance_is.mpr
    (freeBalanceAtTheWeld_of_the_free_readings h)

/-- **F — the free readings at the weld give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_the_free_readings (h : TheFreeReadingsSitAtTheWeld) :
    RiemannHypothesis :=
  RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis.riemannHypothesis_of_freeBalanceAtTheWeld
    (freeBalanceAtTheWeld_of_the_free_readings h)

/-- **F — THE DISPLACEMENTS ARE THE FREE MASS LESS THE DEPOSITS**: the conjunction of the results
above. -/
theorem the_displacements_are_the_free_mass_less_the_deposits_capstone :
    (∀ D : ℕ, 1 ≤ D → S D = freeMass D - 1 - ((M D : ℤ) : ℝ) / 2) ∧
    (∀ D : ℕ, 1 ≤ D → C D + T D =
      Real.exp (-Real.pi * (1 / (D : ℝ) ^ 2)) + ((M D : ℤ) : ℝ) / 2 - freeMass D / 2) ∧
    (TheFreeReadingsSitAtTheWeld →
      RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis.FreeBalanceAtTheWeld) ∧
    (TheFreeReadingsSitAtTheWeld → RET.Convergence.TheDriftReturnsToTheWeld.driftDepth ≤ 1 / 2) ∧
    (TheFreeReadingsSitAtTheWeld → RiemannHypothesis) :=
  ⟨fun _ hD => the_displacements_are_the_free_mass_less_the_deposits hD,
    fun _ hD => the_remainders_are_exchange_partners hD,
    freeBalanceAtTheWeld_of_the_free_readings, driftDepth_le_half_of_the_free_readings,
    riemannHypothesis_of_the_free_readings⟩

/-! ## Axiom footprint -/

#print axioms the_displacements_are_the_free_mass_less_the_deposits
#print axioms the_remainders_are_exchange_partners
#print axioms freeBalanceAtTheWeld_of_the_free_readings
#print axioms driftDepth_le_half_of_the_free_readings
#print axioms riemannHypothesis_of_the_free_readings
#print axioms the_displacements_are_the_free_mass_less_the_deposits_capstone

end RET.Convergence.TheDisplacementsAreTheFreeMassLessTheDeposits
