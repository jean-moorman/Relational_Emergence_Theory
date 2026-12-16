/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGoldenEquationIsTheSelfRelationWithItsLift — the self-relation equation `x · x = x`, with the degree of
  one of the arrow's ends added: at the source's degree its solutions are the arrow's two ends; at the
  sink's degree they are `φ` and `ψ`; on the two-register arena the same equation forces trace `1` and
  determinant minus the added degree; `Mφ` is the unique transfer of the recursion it closes; and regularity
  on the ambient is this equation

## §1 — the equation at the arrow's two ends

`x · x = x + c` with `c` the degree of an end of Nothing's arrow (`MinimalityIsTheArrowsTwoEnds`):

* at the **source's** degree, `0`, the solutions are exactly the arrow's two ends' degrees, `0` and `1`
  (`at_the_source_the_solutions_are_the_ends`);
* at the **sink's** degree, `1`, the solutions are exactly `φ` and `ψ` (`at_the_sink_the_solutions_are_phi_and_psi`);
  they sum to the sink's degree and multiply to its negative (`the_lifts_roots_sum_and_product`), and `φ`
  is the only positive one (`the_positive_solution_is_phi`).

## §2 — the operator form

On the two-register arena (`2 × 2` integer matrices), every matrix satisfies `M² = (tr M)·M − (det M)·1`
(`cayley_hamilton_two`). So a matrix that is not scalar and satisfies `M · M = M + c · 1` has `tr M = 1`
and `det M = −c` (`the_equation_forces_trace_and_determinant`): at the source's degree `(1, 0)`, at the
sink's degree `(1, −1)` (`the_two_ends_force_the_invariants`). Every eigenvalue of a real matrix satisfying
the equation satisfies it (`an_eigenvalue_solves_the_equation`).

## §3 — `Mφ` is the transfer

The recursion "content two steps on is the content one step on plus the content now",
`C (n + 2) = C (n + 1) + C n`, is carried on the state `(C (n+1), C n)` by `Mφ`
(`Mφ_transfers_the_recursion`), and `Mφ` is the only integer matrix sending every `(a, b)` to `(a + b, a)`
(`the_transfer_is_unique`). It satisfies the equation at the sink's degree and is not scalar
(`Mφ_solves_the_lift`, `Mφ_is_not_scalar`), so its trace `1` and determinant `−1` are outputs
(`Mφ_invariants_are_forced`). A content satisfying the recursion with the same ratio `r` at every depth
has `r · r = r + 1` (`no_privileged_depth_gives_the_lift`), and the two ratios `φ`, `ψ` are realized
(`the_two_modes_are_realized`).

## §4 — regularity is the lift

On the ambient's twelve points, regularity on a leg
(`TheAmbientIsForcedByItsEquilibriumAndItsWeld.Regular`) holds exactly when the other leg's squared scale
solves the equation at the sink's degree, and exactly when that squared scale is `φ`
(`regularity_is_the_lift`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
import RET.Convergence.GLTwoZMinimalGenerativeMultiplier
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift

open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)
open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ phi psi phi_add_psi phi_mul_psi one_lt_phi Mφ_sq)

/-! ## §1 — the equation at the arrow's two ends -/

/-- The source's degree, as a real number: `0`. -/
theorem source_deg : (Fintype.card Source.{0} : ℝ) = 0 := by rw [source_degree]; simp

/-- The sink's degree, as a real number: `1`. -/
theorem sink_deg : (Fintype.card Sink.{0} : ℝ) = 1 := by rw [sink_degree]; simp

/-- **F — AT THE SOURCE'S DEGREE THE SOLUTIONS ARE THE ARROW'S TWO ENDS.** -/
theorem at_the_source_the_solutions_are_the_ends (x : ℝ) :
    x * x = x + (Fintype.card Source.{0} : ℝ) ↔
      x = (Fintype.card Source.{0} : ℝ) ∨ x = (Fintype.card Sink.{0} : ℝ) := by
  rw [source_deg, sink_deg, add_zero]
  constructor
  · intro h
    have : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact h1
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- The equation at the sink's degree factors through `φ` and `ψ`. -/
theorem lift_factor (x : ℝ) : x * x - (x + 1) = (x - phi) * (x - psi) := by
  linear_combination x * phi_add_psi - phi_mul_psi

/-- **F — AT THE SINK'S DEGREE THE SOLUTIONS ARE `φ` AND `ψ`.** -/
theorem at_the_sink_the_solutions_are_phi_and_psi (x : ℝ) :
    x * x = x + (Fintype.card Sink.{0} : ℝ) ↔ x = phi ∨ x = psi := by
  rw [sink_deg]
  have hfac := lift_factor x
  constructor
  · intro h
    have : (x - phi) * (x - psi) = 0 := by rw [← hfac]; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · have : (x - phi) * (x - psi) = 0 := by rw [h]; ring
      linarith
    · have : (x - phi) * (x - psi) = 0 := by rw [h]; ring
      linarith

/-- **F — the two solutions sum to the sink's degree and multiply to its negative.** -/
theorem the_lifts_roots_sum_and_product :
    phi + psi = (Fintype.card Sink.{0} : ℝ) ∧ phi * psi = -(Fintype.card Sink.{0} : ℝ) := by
  rw [sink_deg]; exact ⟨phi_add_psi, phi_mul_psi⟩

theorem psi_neg : psi < 0 := by
  have h1 := one_lt_phi
  have h2 := phi_mul_psi
  nlinarith

/-- **F — `φ` IS THE ONLY POSITIVE SOLUTION AT THE SINK'S DEGREE.** -/
theorem the_positive_solution_is_phi {x : ℝ} (hx : 0 < x) :
    x * x = x + (Fintype.card Sink.{0} : ℝ) ↔ x = phi := by
  rw [at_the_sink_the_solutions_are_phi_and_psi]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; have := psi_neg; linarith
  · intro h; left; exact h

/-! ## §2 — the operator form -/

/-- **F — Cayley–Hamilton on the two-register arena**: `M² = (tr M)·M − (det M)·1`. -/
theorem cayley_hamilton_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = Matrix.trace M • M - Matrix.det M • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- A matrix is **scalar** when it is a multiple of the identity. -/
def IsScalar (M : Mat) : Prop := ∃ c : ℤ, M = c • (1 : Mat)

theorem isScalar_iff (M : Mat) : IsScalar M ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · rintro ⟨h01, h10, h⟩
    refine ⟨M 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h]

/-- The equation, read entry by entry. -/
theorem entries_of_the_equation (M : Mat) (c : ℤ) (h : M * M = M + c • (1 : Mat)) :
    M 0 0 * M 0 0 + M 0 1 * M 1 0 = M 0 0 + c ∧
    M 0 0 * M 0 1 + M 0 1 * M 1 1 = M 0 1 ∧
    M 1 0 * M 0 0 + M 1 1 * M 1 0 = M 1 0 ∧
    M 1 0 * M 0 1 + M 1 1 * M 1 1 = M 1 1 + c := by
  have e : ∀ i j, (M * M) i j = (M + c • (1 : Mat)) i j := fun i j => by rw [h]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := e 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this
  · have := e 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h01, smul_eq_mul, mul_zero, add_zero] at this
    exact this
  · have := e 1 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne h10, smul_eq_mul, mul_zero, add_zero] at this
    exact this
  · have := e 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this

/-- **F — THE EQUATION FORCES THE TRACE AND THE DETERMINANT.** A non-scalar matrix of the two-register
arena with `M · M = M + c · 1` has trace `1` and determinant `−c`. -/
theorem the_equation_forces_trace_and_determinant (M : Mat) (c : ℤ)
    (h : M * M = M + c • (1 : Mat)) (hns : ¬ IsScalar M) :
    Matrix.trace M = 1 ∧ Matrix.det M = -c := by
  obtain ⟨e00, e01, e10, e11⟩ := entries_of_the_equation M c h
  rw [isScalar_iff] at hns
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have ht : M 0 0 + M 1 1 = 1 := by
    by_cases hb : M 0 1 = 0
    · by_cases hc : M 1 0 = 0
      · have hne : M 0 0 ≠ M 1 1 := fun h' => hns ⟨hb, hc, h'⟩
        have hp : (M 0 0 - M 1 1) * (M 0 0 + M 1 1 - 1) = 0 := by linear_combination e00 - e11
        rcases mul_eq_zero.mp hp with h1 | h1
        · exact absurd (sub_eq_zero.mp h1) hne
        · linarith
      · have hp : M 1 0 * (M 0 0 + M 1 1 - 1) = 0 := by linear_combination e10
        rcases mul_eq_zero.mp hp with h1 | h1
        · exact absurd h1 hc
        · linarith
    · have hp : M 0 1 * (M 0 0 + M 1 1 - 1) = 0 := by linear_combination e01
      rcases mul_eq_zero.mp hp with h1 | h1
      · exact absurd h1 hb
      · linarith
  exact ⟨ht, by linear_combination (-1 : ℤ) * e00 + M 0 0 * ht⟩

/-- **F — AT THE TWO ENDS: `(1, 0)` AT THE SOURCE'S DEGREE, `(1, −1)` AT THE SINK'S.** -/
theorem the_two_ends_force_the_invariants (M : Mat) (hns : ¬ IsScalar M) :
    (M * M = M + (Fintype.card Source.{0} : ℤ) • (1 : Mat) →
      Matrix.trace M = 1 ∧ Matrix.det M = 0) ∧
    (M * M = M + (Fintype.card Sink.{0} : ℤ) • (1 : Mat) →
      Matrix.trace M = 1 ∧ Matrix.det M = -1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := the_equation_forces_trace_and_determinant M _ h hns
    rw [source_degree] at this; simpa using this
  · have := the_equation_forces_trace_and_determinant M _ h hns
    rw [sink_degree] at this; simpa using this

/-- **F — every eigenvalue of a real matrix satisfying the equation satisfies it.** -/
theorem an_eigenvalue_solves_the_equation (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (h : M * M = M + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (v : Fin 2 → ℝ) (hv : v ≠ 0) (lam : ℝ)
    (hev : M.mulVec v = lam • v) : lam * lam = lam + c := by
  have h1 : (M * M).mulVec v = (lam * lam) • v := by
    rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul]
  have h2 : (M + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec v = (lam + c) • v := by
    rw [Matrix.add_mulVec, hev, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  rw [h, h2] at h1
  have h3 : (lam * lam - (lam + c)) • v = 0 := by rw [sub_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact absurd h4 hv

/-! ## §3 — `Mφ` is the transfer -/

/-- **F — `Mφ` carries the state `(a, b)` to `(a + b, a)`.** -/
theorem Mφ_transfers (a b : ℤ) : Mφ.mulVec ![a, b] = ![a + b, a] := by
  ext i
  fin_cases i <;> simp [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **F — so `Mφ` carries the recursion `C (n + 2) = C (n + 1) + C n` one step on.** -/
theorem Mφ_transfers_the_recursion (C : ℕ → ℤ) (hrec : ∀ n, C (n + 2) = C (n + 1) + C n) (n : ℕ) :
    Mφ.mulVec ![C (n + 1), C n] = ![C (n + 2), C (n + 1)] := by
  rw [Mφ_transfers, hrec]

/-- **F — AND IT IS THE ONLY SUCH MATRIX.** -/
theorem the_transfer_is_unique (A : Mat) (h : ∀ a b : ℤ, A.mulVec ![a, b] = ![a + b, a]) : A = Mφ := by
  have h10 := h 1 0
  have h01 := h 0 1
  have e : ∀ i : Fin 2, (A.mulVec ![1, 0]) i = (![1 + 0, 1] : Fin 2 → ℤ) i := fun i => by rw [h10]
  have f : ∀ i : Fin 2, (A.mulVec ![0, 1]) i = (![0 + 1, 0] : Fin 2 → ℤ) i := fun i => by rw [h01]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e 0
  · simpa [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using f 0
  · simpa [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using e 1
  · simpa [Mφ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using f 1

/-- **F — `Mφ` solves the equation at the sink's degree.** -/
theorem Mφ_solves_the_lift : Mφ * Mφ = Mφ + (Fintype.card Sink.{0} : ℤ) • (1 : Mat) := by
  rw [Mφ_sq, sink_degree, Nat.cast_one, one_smul]

/-- **F — `Mφ` is not scalar.** -/
theorem Mφ_is_not_scalar : ¬ IsScalar Mφ := by
  rw [isScalar_iff]; simp [Mφ]

/-- **F — SO ITS TRACE `1` AND DETERMINANT `−1` ARE OUTPUTS.** -/
theorem Mφ_invariants_are_forced : Matrix.trace Mφ = 1 ∧ Matrix.det Mφ = -1 :=
  (the_two_ends_force_the_invariants Mφ Mφ_is_not_scalar).2 Mφ_solves_the_lift

/-- **F — NO PRIVILEGED DEPTH GIVES THE LIFT.** A content satisfying the recursion with the same ratio at
every depth, and not zero at the start, has that ratio solving the equation at the sink's degree. -/
theorem no_privileged_depth_gives_the_lift (C : ℕ → ℝ) (hrec : ∀ n, C (n + 2) = C (n + 1) + C n)
    (r : ℝ) (hself : ∀ n, C (n + 1) = r * C n) (h0 : C 0 ≠ 0) :
    r * r = r + (Fintype.card Sink.{0} : ℝ) := by
  rw [sink_deg]
  have h2 := hrec 0
  rw [hself 1, hself 0] at h2
  have : (r * r - (r + 1)) * C 0 = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h h0

/-- **F — and the two ratios are realized**: `φⁿ` and `ψⁿ` satisfy the recursion with ratios `φ`, `ψ`. -/
theorem the_two_modes_are_realized :
    (∀ n : ℕ, phi ^ (n + 2) = phi ^ (n + 1) + phi ^ n) ∧
    (∀ n : ℕ, psi ^ (n + 2) = psi ^ (n + 1) + psi ^ n) := by
  have hphi : phi * phi = phi + 1 := by
    have := (at_the_sink_the_solutions_are_phi_and_psi phi).mpr (Or.inl rfl)
    rwa [sink_deg] at this
  have hpsi : psi * psi = psi + 1 := by
    have := (at_the_sink_the_solutions_are_phi_and_psi psi).mpr (Or.inr rfl)
    rwa [sink_deg] at this
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [pow_succ, pow_succ, mul_assoc, hphi]; ring
  · rw [pow_succ, pow_succ, mul_assoc, hpsi]; ring

/-- **F — a positive self-similar content has ratio `φ`.** -/
theorem positive_content_has_ratio_phi (C : ℕ → ℝ) (hrec : ∀ n, C (n + 2) = C (n + 1) + C n)
    (r : ℝ) (hr : 0 < r) (hself : ∀ n, C (n + 1) = r * C n) (h0 : C 0 ≠ 0) : r = phi :=
  (the_positive_solution_is_phi hr).mp (no_privileged_depth_gives_the_lift C hrec r hself h0)

/-! ## §4 — regularity is the lift -/

open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
  (Regular regular_iff_golden legAdvance)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-- **F — REGULARITY IS THE LIFT.** On the ambient's twelve points, regularity on a leg holds exactly when
the other leg's squared scale solves the equation at the sink's degree, and exactly when that squared
scale is `φ`. -/
theorem regularity_is_the_lift (R : Reading ℤ ℝ) (o : Leg) :
    (Regular R o ↔
      R.read (legAdvance (legSwap o)) ^ 2 * R.read (legAdvance (legSwap o)) ^ 2 =
        R.read (legAdvance (legSwap o)) ^ 2 + (Fintype.card Sink.{0} : ℝ)) ∧
    (Regular R o ↔ R.read (legAdvance (legSwap o)) ^ 2 = phi) := by
  obtain ⟨h1, h2⟩ := regular_iff_golden R o
  refine ⟨?_, ?_⟩
  · rw [h1, sink_deg, sq (R.read (legAdvance (legSwap o)) ^ 2)]
  · rw [h2, RET.Convergence.MutualForcingNoSelfMediation.registers_share_phi]

/-! ## §5 — capstone -/

/-- **F (capstone) — the golden equation is the self-relation with its lift.**
(i) `x · x = x + c`: at the source's degree its solutions are the arrow's two ends; at the sink's degree
they are `φ` and `ψ`, summing to the sink's degree and multiplying to its negative, `φ` the only positive one.
(ii) On the two-register arena a non-scalar `M` with `M · M = M + c · 1` has trace `1` and determinant `−c`;
every eigenvalue solves the equation.
(iii) `Mφ` is the unique transfer of `C (n + 2) = C (n + 1) + C n`, solves the equation at the sink's degree,
and so has trace `1` and determinant `−1`; a self-similar content's ratio solves the equation, positively `φ`.
(iv) Regularity on the ambient is the equation at the sink's degree on a squared scale, which is `φ`. -/
theorem the_golden_equation_is_the_self_relation_with_its_lift :
    (∀ x : ℝ, x * x = x + (Fintype.card Source.{0} : ℝ) ↔
      x = (Fintype.card Source.{0} : ℝ) ∨ x = (Fintype.card Sink.{0} : ℝ)) ∧
    (∀ x : ℝ, x * x = x + (Fintype.card Sink.{0} : ℝ) ↔ x = phi ∨ x = psi) ∧
    (phi + psi = (Fintype.card Sink.{0} : ℝ) ∧ phi * psi = -(Fintype.card Sink.{0} : ℝ)) ∧
    (∀ (M : Mat) (c : ℤ), M * M = M + c • (1 : Mat) → ¬ IsScalar M →
      Matrix.trace M = 1 ∧ Matrix.det M = -c) ∧
    (∀ A : Mat, (∀ a b : ℤ, A.mulVec ![a, b] = ![a + b, a]) → A = Mφ) ∧
    (Matrix.trace Mφ = 1 ∧ Matrix.det Mφ = -1) ∧
    (∀ (C : ℕ → ℝ), (∀ n, C (n + 2) = C (n + 1) + C n) → ∀ r : ℝ, 0 < r →
      (∀ n, C (n + 1) = r * C n) → C 0 ≠ 0 → r = phi) ∧
    (∀ (R : Reading ℤ ℝ) (o : Leg), Regular R o ↔ R.read (legAdvance (legSwap o)) ^ 2 = phi) :=
  ⟨at_the_source_the_solutions_are_the_ends, at_the_sink_the_solutions_are_phi_and_psi,
   the_lifts_roots_sum_and_product, the_equation_forces_trace_and_determinant, the_transfer_is_unique,
   Mφ_invariants_are_forced, positive_content_has_ratio_phi, fun R o => (regularity_is_the_lift R o).2⟩

/-! ## Axiom footprint -/

#print axioms at_the_source_the_solutions_are_the_ends
#print axioms at_the_sink_the_solutions_are_phi_and_psi
#print axioms the_positive_solution_is_phi
#print axioms cayley_hamilton_two
#print axioms the_equation_forces_trace_and_determinant
#print axioms the_two_ends_force_the_invariants
#print axioms an_eigenvalue_solves_the_equation
#print axioms the_transfer_is_unique
#print axioms Mφ_invariants_are_forced
#print axioms no_privileged_depth_gives_the_lift
#print axioms positive_content_has_ratio_phi
#print axioms regularity_is_the_lift
#print axioms the_golden_equation_is_the_self_relation_with_its_lift

end RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift
