/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGeneratorIsTheSquareOfALeg — the generator is two legs, so its determinant is `+1`; a leg
  reverses orientation, so its determinant is `−1`; the generator's trace is the minimal hyperbolic
  `3`, so a leg's trace is `±1` and a leg satisfies `L² = ±L + 1`; its eigenvalues are the radial
  pair. The return matrix is not an input: its spectrum is an output of the legs

## The three facts about the legs

  * **the generator is two legs.** No leg follows itself and the minimal closing traversal is two legs
    (`TheLegsForceTheDoubling.minimal_closing_traversal`); generation is the return
    (`OnlyTheCascadeGenerates`). So a lattice map realising the generator is `G = L · L` for a lattice
    map `L` realising one leg;
  * **a leg reverses orientation.** The half-return does not close: `orient 1 = −1`
    (`OrientationBinaryAndSystoleDoubling.orient_half`). So `det L = −1`;
  * **the generator's trace is the minimal hyperbolic trace.** A genuine radial pair strictly exceeds
    the collapse boundary `2`, and a trace is a count, so the least admissible trace is `2 + 1`
    (`RadialBinaryCollapseIsTheTraceBoundary.minimal_trace_is_boundary_plus_one`).

## The forcing

  * `det G = (det L)² = +1` (`the_generator_preserves_orientation`);
  * for a 2×2 map `tr (L · L) = (tr L)² − 2 · det L` (`trace_of_square`), so with `det L = −1`,
    `tr G = (tr L)² + 2` (`the_generators_trace_is_a_square_plus_two`);
  * at the minimal trace `3`: `tr L = 1 ∨ tr L = −1` (`the_legs_trace_is_a_sign`), and by the 2×2
    relation `L · L = tr L · L − det L · 1`, a leg satisfies `L · L = ± L + 1`
    (`the_leg_satisfies_its_polynomial`);
  * so every power obeys the recurrence `L^(n+2) = ± L^(n+1) + L^n` (`the_powers_recur`);
  * a real eigenvalue of a leg of trace `1` satisfies `λ² = λ + 1`, so it is `φ` or `ψ`
    (`the_legs_eigenvalues_are_the_radial_pair`), and of a leg of trace `−1` it is `−φ` or `−ψ`.

`Mφ` is one such leg (`Mφ_is_a_leg`): `det Mφ = −1`, `tr Mφ = 1`, `tr (Mφ · Mφ) = 3`.

## Each fact is load-bearing

  * **without the leg's reversal**: a leg with `det = +1` would need `(tr L)² = 5` to reach the
    generator's trace `3`, and no integer satisfies that
    (`a_preserving_leg_does_not_reach_the_generator`);
  * **at a trace other than the minimal one**: trace `4` would need `(tr L)² = 2`, which no integer
    satisfies (`trace_four_has_no_leg`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheLegsForceTheDoubling
import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import RET.Convergence.ArenaIsTheTwoRegisterLattice
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGeneratorIsTheSquareOfALeg

open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ det_Mφ trace_Mφ Mφ_sq_explicit phi psi phi_mul_psi
  phi_add_psi)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient orient_half)

/-! ## §1 — the three facts about the legs -/

/-- **F (re-exported) — the generator is two legs.** The minimal closing traversal of the legs has
length two. -/
theorem the_generator_is_two_legs :
    ∀ (k : ℕ), 0 < k → ∀ l, RET.Convergence.TheLegsForceTheDoubling.legSwap^[k] l = l → 2 ≤ k :=
  RET.Convergence.TheLegsForceTheDoubling.minimal_closing_traversal

/-- **F (re-exported) — a leg reverses orientation.** -/
theorem a_leg_reverses_orientation : orient 1 = -1 := orient_half

/-- **F (re-exported) — the least admissible trace is one step past the collapse boundary.** -/
theorem the_minimal_trace : ∀ t : ℤ, 2 < t → 2 + 1 ≤ t :=
  fun _ h => RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.minimal_trace_is_boundary_plus_one h

/-! ## §2 — the forcing -/

/-- **F — the generator preserves orientation.** -/
theorem the_generator_preserves_orientation (L : Mat) (hL : L.det = -1) : (L * L).det = 1 := by
  rw [Matrix.det_mul, hL]; norm_num

/-- **F — the trace of a square.** For a 2×2 map, `tr (L · L) = (tr L)² − 2 · det L`. -/
theorem trace_of_square (L : Mat) : (L * L).trace = L.trace ^ 2 - 2 * L.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **F — the generator's trace is a square plus two.** -/
theorem the_generators_trace_is_a_square_plus_two (L : Mat) (hL : L.det = -1) :
    (L * L).trace = L.trace ^ 2 + 2 := by
  rw [trace_of_square, hL]; ring

/-- **F — at the minimal trace the leg's trace is a sign.** -/
theorem the_legs_trace_is_a_sign (L : Mat) (hL : L.det = -1) (hG : (L * L).trace = 3) :
    L.trace = 1 ∨ L.trace = -1 := by
  rw [the_generators_trace_is_a_square_plus_two L hL] at hG
  have h1 : L.trace ^ 2 = 1 := by linarith
  have h2 : (L.trace - 1) * (L.trace + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; linarith
  · right; linarith

/-- **F — the 2×2 relation.** `L · L = tr L · L − det L · 1`. -/
theorem two_by_two_relation (L : Mat) : L * L = L.trace • L - L.det • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.trace_fin_two, Matrix.det_fin_two, smul_eq_mul] <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, if_true, if_false, zero_ne_one,
      one_ne_zero, mul_one, mul_zero, sub_zero] <;> ring

/-- **F — A LEG SATISFIES ITS POLYNOMIAL.** With `det L = −1`, `L · L = tr L · L + 1`, and at the
minimal generator trace that is `L · L = L + 1` or `L · L = −L + 1`. -/
theorem the_leg_satisfies_its_polynomial (L : Mat) (hL : L.det = -1) (hG : (L * L).trace = 3) :
    L * L = L + 1 ∨ L * L = -L + 1 := by
  have hrel := two_by_two_relation L
  rw [hL] at hrel
  rcases the_legs_trace_is_a_sign L hL hG with h | h
  · left; rw [hrel, h]; simp
  · right; rw [hrel, h]; simp

/-- **F — so its powers recur.** -/
theorem the_powers_recur (L : Mat) (hL : L.det = -1) (hG : (L * L).trace = 3) (n : ℕ) :
    L ^ (n + 2) = L ^ (n + 1) + L ^ n ∨ L ^ (n + 2) = -L ^ (n + 1) + L ^ n := by
  have hpow : L ^ (n + 2) = L ^ n * (L * L) := by rw [pow_add, sq]
  rcases the_leg_satisfies_its_polynomial L hL hG with h | h
  · left; rw [hpow, h, mul_add, mul_one, ← pow_succ]
  · right; rw [hpow, h, mul_add, mul_one, mul_neg, ← pow_succ]

/-- **F — the eigenvalues of a leg of trace `1` are the radial pair.** A real `λ` with `λ² = λ + 1` is
`φ` or `ψ`. -/
theorem the_legs_eigenvalues_are_the_radial_pair (lam : ℝ) (h : lam ^ 2 = lam + 1) :
    lam = phi ∨ lam = psi := by
  have h0 : (lam - phi) * (lam - psi) = 0 := by
    have hs := phi_add_psi
    have hp := phi_mul_psi
    linear_combination h - lam * hs + hp
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; linarith
  · right; linarith

/-- **F — and of a leg of trace `−1`, their negatives.** -/
theorem the_other_branch (lam : ℝ) (h : lam ^ 2 = -lam + 1) : lam = -phi ∨ lam = -psi := by
  rcases the_legs_eigenvalues_are_the_radial_pair (-lam) (by linear_combination h) with h1 | h1
  · left; linarith
  · right; linarith

/-- **F — `Mφ` is one such leg.** -/
theorem Mφ_is_a_leg : Mφ.det = -1 ∧ Mφ.trace = 1 ∧ (Mφ * Mφ).trace = 3 := by
  refine ⟨det_Mφ, trace_Mφ, ?_⟩
  rw [Mφ_sq_explicit]; simp [Matrix.trace_fin_two]

/-! ## §3 — each fact is load-bearing -/

/-- **F — without the leg's reversal, no leg reaches the generator.** A leg with `det = +1` and
generator trace `3` would need `(tr L)² − 2 = 3`, which no integer satisfies. -/
theorem a_preserving_leg_does_not_reach_the_generator (L : Mat) (hL : L.det = 1) :
    (L * L).trace ≠ 3 := by
  rw [trace_of_square, hL]
  intro h
  have h5 : L.trace ^ 2 = 5 := by linarith
  have hb : L.trace ^ 2 ≤ 4 ∨ 9 ≤ L.trace ^ 2 := by
    rcases le_or_gt (|L.trace|) 2 with h2 | h2
    · left; nlinarith [abs_nonneg L.trace, sq_abs L.trace]
    · right; have : 3 ≤ |L.trace| := by omega
      nlinarith [abs_nonneg L.trace, sq_abs L.trace]
  rcases hb with hb | hb <;> omega

/-- **F — at a trace other than the minimal one, no leg exists.** Trace `4` would need
`(tr L)² = 2`. -/
theorem trace_four_has_no_leg (L : Mat) (hL : L.det = -1) : (L * L).trace ≠ 4 := by
  rw [the_generators_trace_is_a_square_plus_two L hL]
  intro h
  have h2 : L.trace ^ 2 = 2 := by linarith
  have hb : L.trace ^ 2 ≤ 1 ∨ 4 ≤ L.trace ^ 2 := by
    rcases le_or_gt (|L.trace|) 1 with h1 | h1
    · left; nlinarith [abs_nonneg L.trace, sq_abs L.trace]
    · right; have : 2 ≤ |L.trace| := by omega
      nlinarith [abs_nonneg L.trace, sq_abs L.trace]
  rcases hb with hb | hb <;> omega

/-! ## §4 — capstone -/

/-- **F (capstone) — the generator is the square of a leg.**

(i) The minimal closing traversal is two legs; a leg reverses orientation; the least admissible
trace is one step past the collapse boundary.
(ii) For a leg `L` with `det L = −1`: the generator `L · L` has `det = +1` and trace `(tr L)² + 2`;
at the minimal trace `3`, `tr L = ±1`, `L · L = ± L + 1`, and every power recurs.
(iii) A real eigenvalue of a leg of trace `1` is `φ` or `ψ`.
(iv) `Mφ` is such a leg.
(v) A leg with `det = +1` never reaches generator trace `3`, and no leg reaches trace `4`. -/
theorem the_generator_is_the_square_of_a_leg :
    (∀ (k : ℕ), 0 < k → ∀ l, RET.Convergence.TheLegsForceTheDoubling.legSwap^[k] l = l → 2 ≤ k) ∧
    orient 1 = -1 ∧
    (∀ t : ℤ, 2 < t → 2 + 1 ≤ t) ∧
    (∀ L : Mat, L.det = -1 → (L * L).det = 1 ∧ (L * L).trace = L.trace ^ 2 + 2) ∧
    (∀ L : Mat, L.det = -1 → (L * L).trace = 3 →
      (L.trace = 1 ∨ L.trace = -1) ∧ (L * L = L + 1 ∨ L * L = -L + 1)) ∧
    (∀ lam : ℝ, lam ^ 2 = lam + 1 → lam = phi ∨ lam = psi) ∧
    (Mφ.det = -1 ∧ Mφ.trace = 1 ∧ (Mφ * Mφ).trace = 3) ∧
    (∀ L : Mat, L.det = 1 → (L * L).trace ≠ 3) ∧
    (∀ L : Mat, L.det = -1 → (L * L).trace ≠ 4) :=
  ⟨the_generator_is_two_legs, a_leg_reverses_orientation, the_minimal_trace,
   fun L hL => ⟨the_generator_preserves_orientation L hL, the_generators_trace_is_a_square_plus_two L hL⟩,
   fun L hL hG => ⟨the_legs_trace_is_a_sign L hL hG, the_leg_satisfies_its_polynomial L hL hG⟩,
   the_legs_eigenvalues_are_the_radial_pair, Mφ_is_a_leg,
   a_preserving_leg_does_not_reach_the_generator, trace_four_has_no_leg⟩

/-! ## Axiom footprint -/

#print axioms the_generator_preserves_orientation
#print axioms trace_of_square
#print axioms the_generators_trace_is_a_square_plus_two
#print axioms the_legs_trace_is_a_sign
#print axioms two_by_two_relation
#print axioms the_leg_satisfies_its_polynomial
#print axioms the_powers_recur
#print axioms the_legs_eigenvalues_are_the_radial_pair
#print axioms the_other_branch
#print axioms Mφ_is_a_leg
#print axioms a_preserving_leg_does_not_reach_the_generator
#print axioms trace_four_has_no_leg
#print axioms the_generator_is_the_square_of_a_leg

end RET.Convergence.TheGeneratorIsTheSquareOfALeg
