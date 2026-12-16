/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFreeBalanceIsTheOrientationOnTheDisplacements — each cover's residue splits at its rung's weld into
  the deposit `½` and a displacement the ends' exchange reverses; the deposits give back half the free
  balance, so the free balance at its own weld is the bedrock, the self-relation-free orientation read on
  the displacements, and the two remainders localized at the weld

## §1 — the residue of a cover, read on its own rung and on the circle

For a cover `n ≥ 1` the carry's residue of `D` at modulus `n`, per unit of the modulus, is the fractional
part of `D/n` (`residue_div_eq_fract`). The **displacement** of a residue `r` from its rung's weld is
`r − ½`. The ends' exchange `σ ↦ 1 − σ` reverses it (`the_exchange_reverses_the_displacement`), and the
weld `½` is the one residue with no displacement (`no_displacement_iff_the_weld`). Read on the phase circle,
the residue of `y` is `y` itself (`the_circle_reads_the_fract`), and `y`'s displacement vanishes exactly
when `y` reads as the half-turn (`no_displacement_iff_the_half_turn`).

## §2 — the decomposition

`displacement y := Int.fract y − ½`, and the orientation read on the covers' displacements at `D` is
`S D := ∑_{n ≤ D} μ(n) · displacement (D/n)`. The deposits contribute half the free balance,
`∑_{n ≤ D} μ(n) · ½ = M(D)/2` (`the_deposits_give_half_the_free_balance`), so from
`TheFreeBalanceSplitsAtItsWeld.the_free_balance_at_its_own_weld`:

  > `M(D) = 2 + 2·S(D) + 4·C(D) + 4·T(D) − 4·e^{−π/D²}` (`the_free_balance_is_the_orientation_on_the_displacements`)

with `C(D) = D ∑_{d ≤ D} (μ(d)/d) ω(1/(d² · (1/D²)))` and `T(D) = ∑_{d > D} μ(d) ω(d² · (1/D²))`, the two
remainders of that theorem.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFreeBalanceSplitsAtItsWeld
import RET.Convergence.TheLandingsAreThePassageCount
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements

open Real Finset
open RET.Convergence.TheFreeBalanceSplitsAtItsWeld (muR M_cast the_free_balance_at_its_own_weld)
open RET.Convergence.TheFoldAtTheJointNode (omega)
open RET.Neuro.WeldIsCarryNotErasure (residue)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-! ## §1 — the residue of a cover, on its rung and on the circle -/

/-- **F — the carry's residue per unit of the modulus is the fractional part.** -/
theorem residue_div_eq_fract {n : ℝ} (hn : 0 < n) (D : ℝ) : residue n D / n = Int.fract (D / n) := by
  unfold residue Int.fract
  field_simp

/-- The **displacement** of a residue from its rung's weld. -/
noncomputable def displacementOf (r : ℝ) : ℝ := r - 1 / 2

/-- **F — the ends' exchange reverses the displacement.** -/
theorem the_exchange_reverses_the_displacement (r : ℝ) :
    displacementOf (feScale r) = -displacementOf r := by
  unfold displacementOf feScale; ring

/-- **F — the weld is the one residue with no displacement.** -/
theorem no_displacement_iff_the_weld (r : ℝ) : displacementOf r = 0 ↔ r = 1 / 2 := by
  unfold displacementOf; constructor <;> intro h <;> linarith

/-- The **displacement of `y`**: its residue on the unit rung, less the weld. -/
noncomputable def displacement (y : ℝ) : ℝ := displacementOf (Int.fract y)

/-- **F — read on the phase circle, the residue of `y` is `y`.** -/
theorem the_circle_reads_the_fract (y : ℝ) : ((Int.fract y : ℝ) : PhaseCircle) = (y : PhaseCircle) := by
  have h := RET.Convergence.TheLandingsAreThePassageCount.the_circle_reads_the_residue y
  have hr : residue 1 y = Int.fract y := by
    unfold residue Int.fract; simp
  rw [hr] at h
  exact h

/-- **F — `y`'s displacement vanishes exactly when `y` reads as the half-turn.** -/
theorem no_displacement_iff_the_half_turn (y : ℝ) :
    displacement y = 0 ↔ (y : PhaseCircle) = half := by
  unfold displacement
  rw [no_displacement_iff_the_weld, ← the_circle_reads_the_fract]
  unfold half
  have hf : Int.fract y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]; exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hh : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by norm_num
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hf hh).symm

/-! ## §2 — the decomposition -/

/-- The **orientation on the displacements**: `∑_{n ≤ D} μ(n) · displacement (D/n)`. -/
noncomputable def S (D : ℕ) : ℝ := ∑ n ∈ Ioc 0 D, muR n * displacement ((D : ℝ) / n)

/-- The remainder below the weld. -/
noncomputable def C (D : ℕ) : ℝ :=
  (D : ℝ) * ∑ d ∈ Ioc 0 D, muR d / d * omega (1 / ((d : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2)))

/-- The remainder above the weld. -/
noncomputable def T (D : ℕ) : ℝ :=
  ∑' k : ℕ, muR (k + D + 1) * omega (((k + D + 1 : ℕ) : ℝ) ^ 2 * (1 / (D : ℝ) ^ 2))

/-- **F — the deposits give back half the free balance.** -/
theorem the_deposits_give_half_the_free_balance (D : ℕ) :
    ∑ n ∈ Ioc 0 D, muR n * (1 / 2) = ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) / 2 := by
  rw [M_cast, ← sum_mul]; ring

/-- **F — each cover's residue is its deposit plus its displacement.** -/
theorem the_residues_split_at_their_weld (D : ℕ) :
    ∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n)
      = ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) / 2 + S D := by
  rw [← the_deposits_give_half_the_free_balance, S, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  rw [residue_div_eq_fract hn0, displacement, displacementOf]
  ring

/-- **F — THE FREE BALANCE IS THE ORIENTATION ON THE DISPLACEMENTS.**
`M(D) = 2 + 2·S(D) + 4·C(D) + 4·T(D) − 4·e^{−π/D²}`. -/
theorem the_free_balance_is_the_orientation_on_the_displacements {D : ℕ} (hD : 1 ≤ D) :
    ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ)
      = 2 + 2 * S D + 4 * C D + 4 * T D - 4 * Real.exp (-π * (1 / (D : ℝ) ^ 2)) := by
  have h := the_free_balance_at_its_own_weld hD
  rw [the_residues_split_at_their_weld] at h
  unfold C T
  linear_combination 2 * h

/-! ## §3 — capstone -/

/-- **F (capstone) — the free balance is the orientation on the displacements.**

(i) A cover's residue per unit of its modulus is the fractional part of `D/n`; the ends' exchange
reverses a residue's displacement from the weld, and the weld is the one residue with none; read on the
phase circle the residue of `y` is `y`, and `y` has no displacement exactly when it reads as the
half-turn.
(ii) The deposits give back half the free balance, and each cover's residue is its deposit plus its
displacement.
(iii) `M(D) = 2 + 2·S(D) + 4·C(D) + 4·T(D) − 4·e^{−π/D²}`. -/
theorem the_free_balance_is_the_orientation_on_the_displacements_capstone :
    (∀ (n : ℝ), 0 < n → ∀ D : ℝ, residue n D / n = Int.fract (D / n)) ∧
    (∀ r : ℝ, displacementOf (feScale r) = -displacementOf r) ∧
    (∀ r : ℝ, displacementOf r = 0 ↔ r = 1 / 2) ∧
    (∀ y : ℝ, ((Int.fract y : ℝ) : PhaseCircle) = (y : PhaseCircle)) ∧
    (∀ y : ℝ, displacement y = 0 ↔ (y : PhaseCircle) = half) ∧
    (∀ D : ℕ, ∑ n ∈ Ioc 0 D, muR n * (1 / 2) =
      ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) / 2) ∧
    (∀ D : ℕ, ∑ n ∈ Ioc 0 D, muR n * (residue (n : ℝ) (D : ℝ) / n)
      = ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ) / 2 + S D) ∧
    (∀ D : ℕ, 1 ≤ D → ((RET.Convergence.TheDriftReturnsToTheWeld.M D : ℤ) : ℝ)
      = 2 + 2 * S D + 4 * C D + 4 * T D - 4 * Real.exp (-π * (1 / (D : ℝ) ^ 2))) :=
  ⟨fun _ hn D => residue_div_eq_fract hn D, the_exchange_reverses_the_displacement,
   no_displacement_iff_the_weld, the_circle_reads_the_fract, no_displacement_iff_the_half_turn,
   the_deposits_give_half_the_free_balance, the_residues_split_at_their_weld,
   fun _ hD => the_free_balance_is_the_orientation_on_the_displacements hD⟩

/-! ## Axiom footprint -/

#print axioms residue_div_eq_fract
#print axioms the_exchange_reverses_the_displacement
#print axioms no_displacement_iff_the_weld
#print axioms the_circle_reads_the_fract
#print axioms no_displacement_iff_the_half_turn
#print axioms the_deposits_give_half_the_free_balance
#print axioms the_residues_split_at_their_weld
#print axioms the_free_balance_is_the_orientation_on_the_displacements
#print axioms the_free_balance_is_the_orientation_on_the_displacements_capstone

end RET.Convergence.TheFreeBalanceIsTheOrientationOnTheDisplacements
