/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegsGeneratorStretchesAreTheGenuinePair — a leg's generator stretches are exactly `φ²` and
  `ψ² = (φ²)⁻¹`; and for a leg reversing orientation, resting only at the origin is the generator's
  trace being `3`

## §1 — the genuine pair

A leg's generator stretch (`TheLegRestsOnlyAtTheOrigin.IsALegsGeneratorStretch`) is an eigenvalue of
`L · L` for an integer `L` with `det L = −1` resting only at the origin. The generator has trace `3`
(`TheLegRestsOnlyAtTheOrigin.the_generators_trace_is_three`) and determinant `1`, so by
Cayley–Hamilton an eigenvalue `r` satisfies `r² = 3r − 1`, whose roots are `φ²` and `ψ²`
(`isALegsGeneratorStretch_iff_pair`). Both are attained on `Mφ`: `(φ, 1)` is stretched by `φ²`
(`TheLegRestsOnlyAtTheOrigin.Mφ_expands_by_phi_sq`) and `(ψ, 1)` by `ψ²` (`Mφ_contracts_by_psi_sq`).
The contracting member is the inverse of the expanding one (`psi_sq_eq_inv`).

## §2 — two grounds, one condition

For `det L = −1`, resting only at the origin is `tr (L · L) = 3`
(`rests_only_at_the_origin_iff_generator_trace_three`): the leg's displacement is unimodular exactly when its
trace is `±1` (`TheLegRestsOnlyAtTheOrigin.restsOnlyAtTheOrigin_iff`, `det_sub_one`), which is the
generator's trace being `3` (`TheGeneratorIsTheSquareOfALeg.the_legs_trace_is_a_sign`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheLegRestsOnlyAtTheOrigin

namespace RET.Convergence.TheLegsGeneratorStretchesAreTheGenuinePair

open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ phi psi phi_add_psi phi_mul_psi one_lt_phi det_Mφ)
open RET.Convergence.TheLegRestsOnlyAtTheOrigin
  (IsALegsGeneratorStretch RestsOnlyAtTheOrigin Mφ_rests_only_at_the_origin
   the_generators_trace_is_three Mφ_expands_by_phi_sq)

/-! ## §1 — the genuine pair -/

/-- **F — `Mφ · Mφ` stretches `(ψ, 1)` by `ψ²`.** -/
theorem Mφ_contracts_by_psi_sq :
    ((Mφ * Mφ).map (Int.cast : ℤ → ℝ)).mulVec ![psi, 1] = psi ^ 2 • ![psi, 1] := by
  have hpsi : psi * psi = psi + 1 := by
    have hs := phi_add_psi; have hp := phi_mul_psi
    have h1 : psi = 1 - phi := by linarith
    rw [h1] at hp ⊢; nlinarith
  rw [RET.Convergence.GL2ZMobiusOrbits.Mφ_sq_explicit]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [hpsi]

/-- **F — A LEG'S GENERATOR STRETCHES ARE EXACTLY `φ²` AND `ψ²`.** -/
theorem isALegsGeneratorStretch_iff_pair {r : ℝ} :
    IsALegsGeneratorStretch r ↔ r = phi ^ 2 ∨ r = psi ^ 2 := by
  constructor
  · rintro ⟨L, v, hdet, hrest, hv, hev⟩
    set G : Matrix (Fin 2) (Fin 2) ℝ := (L * L).map (Int.cast : ℤ → ℝ) with hG
    have htr : G.trace = 3 := by
      have := AddMonoidHom.map_trace (Int.castAddHom ℝ) (L * L)
      rw [the_generators_trace_is_three L hdet hrest] at this
      simpa [hG] using this.symm
    have hdG : G.det = 1 := by
      have := RingHom.map_det (Int.castRingHom ℝ) (L * L)
      rw [Matrix.det_mul, hdet] at this
      simpa [hG] using this.symm
    have hch := RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift.cayley_hamilton_two G
    rw [htr, hdG] at hch
    have e1 : (G * G).mulVec v = (r * r) • v := by
      rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul]
    have e2 : (G * G).mulVec v = (3 * r - 1) • v := by
      rw [hch, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hev, Matrix.one_mulVec,
        smul_smul, one_smul, sub_smul, one_smul]
    have e3 : (r * r - (3 * r - 1)) • v = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
    have hq : r * r = 3 * r - 1 := by
      rcases smul_eq_zero.mp e3 with h4 | h4
      · linarith
      · exact absurd h4 hv
    have hs := phi_add_psi
    have hp := phi_mul_psi
    have hfac : (r - phi ^ 2) * (r - psi ^ 2) = 0 := by
      have hsq : phi ^ 2 + psi ^ 2 = 3 := by nlinarith
      have hpp : phi ^ 2 * psi ^ 2 = 1 := by rw [← mul_pow, hp]; norm_num
      linear_combination hq - r * hsq + hpp
    rcases mul_eq_zero.mp hfac with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · exact ⟨Mφ, ![phi, 1], det_Mφ, Mφ_rests_only_at_the_origin,
        fun h0 => by simpa using congrFun h0 1, Mφ_expands_by_phi_sq⟩
    · exact ⟨Mφ, ![psi, 1], det_Mφ, Mφ_rests_only_at_the_origin,
        fun h0 => by simpa using congrFun h0 1, Mφ_contracts_by_psi_sq⟩

/-- **F — the contracting member is the inverse of the expanding one.** -/
theorem psi_sq_eq_inv : psi ^ 2 = (phi ^ 2)⁻¹ := by
  have hp := phi_mul_psi
  have h1 : psi ^ 2 * phi ^ 2 = 1 := by rw [← mul_pow, mul_comm, hp]; norm_num
  exact eq_inv_of_mul_eq_one_left h1

/-! ## §2 — two grounds, one condition -/

/-- **F — TWO GROUNDS, ONE CONDITION.** For a leg reversing orientation, resting only at the origin is
the generator's trace being `3`. -/
theorem rests_only_at_the_origin_iff_generator_trace_three (L : Mat) (hdet : L.det = -1) :
    RestsOnlyAtTheOrigin L ↔ (L * L).trace = 3 := by
  constructor
  · exact the_generators_trace_is_three L hdet
  · intro h3
    rw [RET.Convergence.TheLegRestsOnlyAtTheOrigin.restsOnlyAtTheOrigin_iff,
      RET.Convergence.TheLegRestsOnlyAtTheOrigin.det_sub_one, hdet]
    rcases RET.Convergence.TheGeneratorIsTheSquareOfALeg.the_legs_trace_is_a_sign L hdet h3 with h | h
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num

/-! ## §3 — capstone -/

/-- **F (capstone) — a leg's generator stretches are the genuine pair.** A real is a leg's generator
stretch exactly when it is `φ²` or `ψ²`; `ψ² = (φ²)⁻¹`; and for a leg reversing orientation, resting
only at the origin is the generator's trace being `3`. -/
theorem the_legs_generator_stretches_are_the_genuine_pair :
    (∀ r : ℝ, IsALegsGeneratorStretch r ↔ r = phi ^ 2 ∨ r = psi ^ 2) ∧
    psi ^ 2 = (phi ^ 2)⁻¹ ∧
    (∀ L : Mat, L.det = -1 → (RestsOnlyAtTheOrigin L ↔ (L * L).trace = 3)) :=
  ⟨fun _ => isALegsGeneratorStretch_iff_pair, psi_sq_eq_inv, rests_only_at_the_origin_iff_generator_trace_three⟩

/-! ## Axiom footprint -/

#print axioms Mφ_contracts_by_psi_sq
#print axioms isALegsGeneratorStretch_iff_pair
#print axioms psi_sq_eq_inv
#print axioms rests_only_at_the_origin_iff_generator_trace_three
#print axioms the_legs_generator_stretches_are_the_genuine_pair

end RET.Convergence.TheLegsGeneratorStretchesAreTheGenuinePair
