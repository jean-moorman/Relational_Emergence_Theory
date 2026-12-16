/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGenuinePairHasAContractingMember — an integer unit is its own inverse, so it carries no genuine
  radial pair and acts as an involution; a genuine pair is an expansion with its own contraction; the
  minimal pair's contracting member is `(φ²)⁻¹`, which is the shipped contraction flow at unit time;
  and the rate reads the same from either member

A determinant-one pair in the radial register is `{λ, λ⁻¹}`, an expansion together with its own
contraction (`RadialBinaryCollapseIsTheTraceBoundary`).

## §1 — an integer unit carries no genuine pair

An integer unit squares to one (`int_unit_sq_one`), so it is its own inverse
(`int_unit_is_self_inverse`) and sits on its pair's own mediator
(`int_unit_sits_on_its_own_mediator`): its pair is not genuinely two
(`int_unit_has_no_genuine_binary`). A register-diagonal determinant-one integer map has unit entries
(`diagonal_entries_are_units`), so the same holds of it (`diagonal_has_no_genuine_binary`).

## §2 — and acts as an involution, so it is not the ladder's step

Acting by an integer unit twice is acting by nothing (`int_unit_acts_as_an_involution`). The scale
ruler is injective, so `scaleAddress 2 ≠ scaleAddress 0`
(`GenerationIsNotRegisterDiagonal.two_steps_do_not_return`). Hence multiplication by an integer unit
is not the step `scaleAddress d ↦ scaleAddress (d + 1)` (`rank_one_cannot_realise_the_ladder`), and a
register-diagonal determinant-one map squares to the identity
(`diagonal_cannot_realise_the_ladder`).

## §3 — a genuine pair has a contracting member

For `λ > 1` the pair is genuine and `0 < λ⁻¹ < 1` (`the_genuine_pair_has_a_contracting_member`). The
doubled level's pair `{φ², φ⁻²}` is genuine with trace `3` (`the_doubled_level_has_a_genuine_binary`,
`the_doubled_level_exceeds_the_boundary`), and its contracting member is `(φ²)⁻¹`
(`the_minimal_pair_contracts`).

## §4 — the shipped contraction flow at unit time is that member

`contractionFlow λ₀ 1 z = (φ²)⁻¹ · z` at `λ₀ = 2 log φ`
(`contractionFlow_unit_is_the_contracting_member`).

## §5 — the rate reads the same from either member

`log ((φ²)⁻¹) = −log φ²` and `log φ² = 2 log φ` (`the_rate_is_direction_symmetric`).
-/

import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import RET.Convergence.RankOneCarriesNoRate
import RET.Convergence.GenerationIsNotRegisterDiagonal
import RET.Convergence.GenerativeContractionFlow
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGenuinePairHasAContractingMember

open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
  (traceOf GenuinelyTwo collapse_is_self_mediation collapse_iff_sq_one genuinelyTwo_iff_ne_one
   phiSq_trace_is_three phiSq_is_genuinely_two phi_pos)
open RET.Convergence.MutualForcingNoSelfMediation (pairExchange)
open RET.Convergence.RankOneCarriesNoRate (dim_one_automorphism_unit)
open RET.Convergence.GenerationIsNotRegisterDiagonal
  (diagonalMap diagonal_det_one_forces_units two_steps_do_not_return
   generation_is_not_register_diagonal)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Convergence.GenerativeContractionFlow (contractionFlow lambda0 lambda0_eq)
open RET.Convergence.GenerativeRateMinimality (phiSq_gt_two)
open RET.Convergence.GL2ZMobiusOrbits (phi one_lt_phi)

/-! ## §1 — an integer unit is its own inverse, so it carries no genuine pair -/

/-- **F — an integer unit squares to one.** -/
theorem int_unit_sq_one (a : ℤ) (ha : IsUnit a) : ((a : ℝ)) ^ 2 = 1 := by
  rcases dim_one_automorphism_unit a ha with h | h <;> subst h <;> norm_num

theorem int_unit_ne_zero (a : ℤ) (ha : IsUnit a) : ((a : ℝ)) ≠ 0 := by
  intro h
  have hsq := int_unit_sq_one a ha
  rw [h] at hsq
  norm_num at hsq

/-- **F — so it is its own inverse.** -/
theorem int_unit_is_self_inverse (a : ℤ) (ha : IsUnit a) : ((a : ℝ)) = ((a : ℝ))⁻¹ :=
  (collapse_iff_sq_one (int_unit_ne_zero a ha)).mpr (int_unit_sq_one a ha)

/-- **F — equivalently, the pair's exchange `x ↦ 1/x` fixes it.** -/
theorem int_unit_sits_on_its_own_mediator (a : ℤ) (ha : IsUnit a) :
    pairExchange 1 ((a : ℝ)) = ((a : ℝ)) :=
  (collapse_is_self_mediation (int_unit_ne_zero a ha)).mp (int_unit_is_self_inverse a ha)

/-- **F — an integer unit's pair is not genuinely two.** -/
theorem int_unit_has_no_genuine_binary (a : ℤ) (ha : IsUnit a) : ¬ GenuinelyTwo ((a : ℝ)) :=
  fun hg => hg (int_unit_is_self_inverse a ha)

/-- **F — a register-diagonal determinant-one integer map has unit entries.** -/
theorem diagonal_entries_are_units (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    IsUnit d₁ ∧ IsUnit d₂ := by
  rcases diagonal_det_one_forces_units d₁ d₂ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
    exact ⟨Int.isUnit_iff.mpr (by norm_num), Int.isUnit_iff.mpr (by norm_num)⟩

/-- **F — so its pair is not genuinely two either.** -/
theorem diagonal_has_no_genuine_binary (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    ¬ GenuinelyTwo ((d₁ : ℝ)) :=
  int_unit_has_no_genuine_binary d₁ (diagonal_entries_are_units d₁ d₂ h).1

/-! ## §2 — an integer unit acts as an involution, so it is not the ladder's step -/

/-- **F — acting by an integer unit twice is acting by nothing.** -/
theorem int_unit_acts_as_an_involution (a : ℤ) (ha : IsUnit a) (x : ℝ) :
    ((a : ℝ)) * (((a : ℝ)) * x) = x := by
  rw [← mul_assoc, ← pow_two, int_unit_sq_one a ha, one_mul]

/-- **F — multiplication by an integer unit is not the step `scaleAddress d ↦ scaleAddress (d + 1)`.**
Two such steps would return `scaleAddress 0` to itself, while `scaleAddress 2 ≠ scaleAddress 0`. -/
theorem rank_one_cannot_realise_the_ladder (a : ℤ) (ha : IsUnit a) :
    ¬ (∀ d : ℝ, ((a : ℝ)) * scaleAddress d = scaleAddress (d + 1)) := by
  intro hstep
  have h0 : ((a : ℝ)) * scaleAddress 0 = scaleAddress 1 := by
    have h := hstep 0; rwa [zero_add] at h
  have h1 : ((a : ℝ)) * scaleAddress 1 = scaleAddress 2 := by
    have h := hstep 1; rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h
  refine two_steps_do_not_return ?_
  rw [← h1, ← h0, int_unit_acts_as_an_involution a ha]

/-- **F (re-exported) — a register-diagonal determinant-one map squares to the identity, while
`scaleAddress 2 ≠ scaleAddress 0`.** -/
theorem diagonal_cannot_realise_the_ladder (d₁ d₂ : ℤ) (h : (diagonalMap d₁ d₂).det = 1) :
    (diagonalMap d₁ d₂ * diagonalMap d₁ d₂ = 1) ∧ scaleAddress 2 ≠ scaleAddress 0 :=
  generation_is_not_register_diagonal d₁ d₂ h

/-! ## §3 — a genuine pair has a contracting member -/

/-- **F — for `λ > 1` the pair is genuine and its other member lies strictly inside the unit.** -/
theorem the_genuine_pair_has_a_contracting_member {lam : ℝ} (h : 1 < lam) :
    GenuinelyTwo lam ∧ 0 < lam⁻¹ ∧ lam⁻¹ < 1 := by
  have hpos : (0 : ℝ) < lam := by linarith
  refine ⟨(genuinelyTwo_iff_ne_one hpos).mpr (by linarith), inv_pos.mpr hpos, ?_⟩
  by_contra hc
  have hc' : (1 : ℝ) ≤ lam⁻¹ := not_lt.mp hc
  have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
  have hge : lam * 1 ≤ lam * lam⁻¹ := mul_le_mul_of_nonneg_left hc' (le_of_lt hpos)
  rw [mul_one, hmul] at hge
  linarith

theorem phiSq_gt_one : 1 < phi ^ 2 := by linarith [phiSq_gt_two]

/-- **F (re-exported) — the doubled level's pair is genuine.** -/
theorem the_doubled_level_has_a_genuine_binary : GenuinelyTwo (phi ^ 2) :=
  phiSq_is_genuinely_two

/-- **F — its trace is `3`, past the collapse boundary `2`.** -/
theorem the_doubled_level_exceeds_the_boundary :
    traceOf (phi ^ 2) = 3 ∧ 2 < traceOf (phi ^ 2) := by
  refine ⟨phiSq_trace_is_three, ?_⟩
  rw [phiSq_trace_is_three]
  norm_num

/-- **F — the doubled level's contracting member is `(φ²)⁻¹`.** -/
theorem the_minimal_pair_contracts : 0 < (phi ^ 2)⁻¹ ∧ (phi ^ 2)⁻¹ < 1 :=
  ⟨(the_genuine_pair_has_a_contracting_member phiSq_gt_one).2.1,
   (the_genuine_pair_has_a_contracting_member phiSq_gt_one).2.2⟩

/-! ## §4 — the shipped contraction flow at unit time is that member -/

/-- **F — `e^{−λ₀·1} = (φ²)⁻¹` at `λ₀ = 2 log φ`.** -/
theorem contraction_unit_factor : Real.exp (-(lambda0 * 1)) = (phi ^ 2)⁻¹ := by
  rw [mul_one, lambda0_eq]
  have hlog : (2 : ℝ) * Real.log phi = Real.log (phi ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, Real.exp_neg, Real.exp_log (pow_pos phi_pos 2)]

/-- **F — the shipped contraction flow at unit time is multiplication by `(φ²)⁻¹`.** -/
theorem contractionFlow_unit_is_the_contracting_member (z : ℂ) :
    contractionFlow lambda0 1 z = (((phi ^ 2)⁻¹ : ℝ) : ℂ) * z := by
  unfold contractionFlow
  rw [contraction_unit_factor]

/-! ## §5 — the rate reads the same from either member -/

/-- **F — `log ((φ²)⁻¹) = −log φ²` and `log φ² = 2 log φ`.** -/
theorem the_rate_is_direction_symmetric :
    Real.log ((phi ^ 2)⁻¹) = - Real.log (phi ^ 2) ∧
    Real.log (phi ^ 2) = 2 * Real.log phi := by
  refine ⟨Real.log_inv _, ?_⟩
  rw [Real.log_pow]
  push_cast
  ring

/-! ## §6 — capstone -/

/-- **F (capstone) — the genuine pair has a contracting member.**

(i) An integer unit is its own inverse, so its pair is not genuinely two; the same holds of a
register-diagonal determinant-one integer map.
(ii) Multiplication by an integer unit is an involution, so it is not the ladder's step.
(iii) For `λ > 1` the pair is genuine with `0 < λ⁻¹ < 1`; the doubled level's pair is genuine with
trace `3`.
(iv) The shipped contraction flow at unit time is multiplication by `(φ²)⁻¹`.
(v) The rate reads the same from either member: `log ((φ²)⁻¹) = −log φ² = −2 log φ`. -/
theorem the_genuine_pair_has_a_contracting_member_capstone :
    (∀ a : ℤ, IsUnit a → ((a : ℝ)) = ((a : ℝ))⁻¹ ∧ ¬ GenuinelyTwo ((a : ℝ))) ∧
    (∀ d₁ d₂ : ℤ, (diagonalMap d₁ d₂).det = 1 → ¬ GenuinelyTwo ((d₁ : ℝ))) ∧
    (∀ a : ℤ, IsUnit a →
      ¬ (∀ d : ℝ, ((a : ℝ)) * scaleAddress d = scaleAddress (d + 1))) ∧
    (∀ lam : ℝ, 1 < lam → GenuinelyTwo lam ∧ 0 < lam⁻¹ ∧ lam⁻¹ < 1) ∧
    (GenuinelyTwo (phi ^ 2) ∧ traceOf (phi ^ 2) = 3) ∧
    (∀ z : ℂ, contractionFlow lambda0 1 z = (((phi ^ 2)⁻¹ : ℝ) : ℂ) * z) ∧
    (Real.log ((phi ^ 2)⁻¹) = - Real.log (phi ^ 2) ∧
      Real.log (phi ^ 2) = 2 * Real.log phi) :=
  ⟨fun a ha => ⟨int_unit_is_self_inverse a ha, int_unit_has_no_genuine_binary a ha⟩,
   diagonal_has_no_genuine_binary,
   rank_one_cannot_realise_the_ladder,
   fun _ h => the_genuine_pair_has_a_contracting_member h,
   ⟨phiSq_is_genuinely_two, phiSq_trace_is_three⟩,
   contractionFlow_unit_is_the_contracting_member,
   the_rate_is_direction_symmetric⟩

/-! ## Axiom footprint -/

#print axioms int_unit_sq_one
#print axioms int_unit_is_self_inverse
#print axioms int_unit_sits_on_its_own_mediator
#print axioms int_unit_has_no_genuine_binary
#print axioms diagonal_entries_are_units
#print axioms diagonal_has_no_genuine_binary
#print axioms int_unit_acts_as_an_involution
#print axioms rank_one_cannot_realise_the_ladder
#print axioms diagonal_cannot_realise_the_ladder
#print axioms the_genuine_pair_has_a_contracting_member
#print axioms the_doubled_level_has_a_genuine_binary
#print axioms the_doubled_level_exceeds_the_boundary
#print axioms the_minimal_pair_contracts
#print axioms contraction_unit_factor
#print axioms contractionFlow_unit_is_the_contracting_member
#print axioms the_rate_is_direction_symmetric
#print axioms the_genuine_pair_has_a_contracting_member_capstone

end RET.Convergence.TheGenuinePairHasAContractingMember
