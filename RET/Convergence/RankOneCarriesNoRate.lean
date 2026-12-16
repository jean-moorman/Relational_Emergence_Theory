/-
Copyright (c) 2026 RET program. GPL-3.0.

# RankOneCarriesNoRate — a rank-one lattice automorphism is `±1`, with spectral radius `1` and entropy
  `0`; the rung `φ²` has entropy `log φ² = 2 log φ > 0`, the geodesic length

A single register's lattice automorphism is an integer unit, `±1` (`dim_one_automorphism_unit`): an
involution, Move 5's swap, which never advances. Its spectral radius is `1`
(`dim_one_spectral_radius_one`) and its entropy `log 1 = 0` (`dim_one_zero_entropy`), so it carries no
rate. The rate lives on the rung: `0 < log φ²` (`the_rung_has_positive_log`), `log φ² = 2 log φ`, and
`log φ² = geodesicLength` (`arena_rate_is_geodesicLength`). Assembled as
`rank_one_has_no_rate_and_the_rung_does`.

The rung is two legs of Nothing's arrow (`TheLegsForceTheDoubling`); the two-register arena is
`ArenaIsTheTwoRegisterLattice`, with `TheArenaIsTheReturnDoubling` tying two legs to its generators.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Int.Basic
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.GenerativeRateMinimality

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.RankOneCarriesNoRate

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — rank one: `±1`, spectral radius `1`, entropy `0` -/

/-- **F — a rank-one lattice automorphism is `±1`.** -/
theorem dim_one_automorphism_unit (a : ℤ) (ha : IsUnit a) : a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp ha

/-- **F — its spectral radius is `1`.** -/
theorem dim_one_spectral_radius_one (a : ℤ) (ha : IsUnit a) : |(a : ℝ)| = 1 := by
  rcases Int.isUnit_iff.mp ha with h | h <;> subst h <;> norm_num

/-- **F — its entropy is `log 1 = 0`.** -/
theorem dim_one_zero_entropy (a : ℤ) (ha : IsUnit a) : Real.log |(a : ℝ)| = 0 := by
  rw [dim_one_spectral_radius_one a ha]; exact Real.log_one

/-! ## §2 — the rung: entropy `log φ² > 0` -/

/-- **F — the rung's entropy is positive: `0 < log φ²`.** -/
theorem the_rung_has_positive_log : 0 < Real.log (phi ^ 2) := by
  have hp : (0 : ℝ) < phi := by linarith [one_lt_phi]
  have h := entropy_pos
  unfold entropy at h
  rw [show phi ^ 2 = phi * phi by ring, Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
  linarith

/-! ## §3 — rank one against the rung -/

/-- **F (assembled) — rank-one entropy is `0`; the rung's is `log φ² = 2 log φ > 0`.**
The rung is two legs (`TheLegsForceTheDoubling`, cited by name). -/
theorem rank_one_has_no_rate_and_the_rung_does :
    (∀ a : ℤ, IsUnit a → Real.log |(a : ℝ)| = 0) ∧
    (0 < Real.log (phi ^ 2)) ∧
    (Real.log (phi ^ 2) = 2 * Real.log phi) := by
  refine ⟨dim_one_zero_entropy, the_rung_has_positive_log, ?_⟩
  have hp : (0 : ℝ) < phi := by linarith [one_lt_phi]
  rw [show phi ^ 2 = phi * phi by ring, Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
  ring

/-- **F — the rung's entropy is the geodesic length `2 log φ`**
(`GenerativeRateMinimality.minimal_generative_entropy`). -/
theorem arena_rate_is_geodesicLength : Real.log (phi ^ 2) = geodesicLength :=
  (GenerativeRateMinimality.minimal_generative_entropy).2.symm

/-! ## Axiom footprint -/

#print axioms dim_one_automorphism_unit
#print axioms dim_one_spectral_radius_one
#print axioms dim_one_zero_entropy
#print axioms arena_rate_is_geodesicLength
#print axioms rank_one_has_no_rate_and_the_rung_does
#print axioms the_rung_has_positive_log

end RET.Convergence.RankOneCarriesNoRate
