/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalfReturnsByRung — the half-returns split into φ²-rungs of length; the rungs are disjoint, every prime lies
  in one, and averaged over the heights each rung's composite squares to its own full returns

`rung k` is the primes in `(φ^{2k}, φ^{2k+2}]`: the half-returns whose length lies in the `k`-th rung of the
systole's ruler. The rungs are pairwise disjoint (`the_rungs_are_disjoint`) and every prime lies in one
(`every_prime_lies_in_a_rung`). Averaged over the heights, each rung's composite squares to its own full returns
(`each_rung_squares_to_its_full_returns`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHalfReturnsSquareToTheFullReturns
import RET.Convergence.TheHalfReturnIsTheSquareRootOfTheFullReturn

open Filter Topology

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalfReturnsByRung

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)
open RET.Convergence.TheHalfReturnsSquareToTheFullReturns (composite halfReturns)

theorem one_lt_phi : 1 < phi := by
  unfold phi
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The `k`-th rung of half-returns: the primes in `(φ^{2k}, φ^{2k+2}]`. -/
noncomputable def rung (k : ℕ) : Finset ℕ :=
  (Finset.range (⌊phi ^ (2 * k + 2)⌋₊ + 1)).filter (fun p => p.Prime ∧ phi ^ (2 * k) < p)

theorem mem_rung {k p : ℕ} :
    p ∈ rung k ↔ p.Prime ∧ phi ^ (2 * k) < p ∧ (p : ℝ) ≤ phi ^ (2 * k + 2) := by
  unfold rung
  have h0 : (0 : ℝ) ≤ phi ^ (2 * k + 2) := by have := one_lt_phi; positivity
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff h0]
  tauto

theorem phi_pow_mono {a b : ℕ} (h : a ≤ b) : phi ^ a ≤ phi ^ b :=
  pow_le_pow_right₀ one_lt_phi.le h

/-- **F — the rungs are disjoint.** -/
theorem the_rungs_are_disjoint {k j : ℕ} (hkj : k ≠ j) : Disjoint (rung k) (rung j) := by
  rw [Finset.disjoint_left]
  intro p hk hj
  rw [mem_rung] at hk hj
  rcases lt_or_gt_of_ne hkj with h | h
  · have := phi_pow_mono (show 2 * k + 2 ≤ 2 * j by omega); linarith [hk.2.2, hj.2.1]
  · have := phi_pow_mono (show 2 * j + 2 ≤ 2 * k by omega); linarith [hj.2.2, hk.2.1]

/-- **F — every prime lies in a rung.** -/
theorem every_prime_lies_in_a_rung {p : ℕ} (hp : p.Prime) : ∃ k, p ∈ rung k := by
  have hex : ∃ k : ℕ, (p : ℝ) ≤ phi ^ (2 * k + 2) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) one_lt_phi
    exact ⟨n, hn.le.trans (phi_pow_mono (by omega))⟩
  classical
  refine ⟨Nat.find hex, mem_rung.mpr ⟨hp, ?_, Nat.find_spec hex⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; exact_mod_cast hp.one_lt
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hmin
    rwa [show 2 * (Nat.find hex - 1) + 2 = 2 * Nat.find hex by omega] at hmin

/-- **F — EACH RUNG SQUARES TO ITS FULL RETURNS.** Averaged over the heights, the `k`-th rung's composite at
depth `σ` has mean square `∑_{p ∈ rung k} p^{−2σ}`. -/
theorem each_rung_squares_to_its_full_returns (σ : ℝ) (k : ℕ) :
    Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T,
          composite (rung k) (halfReturns σ) t * (starRingEnd ℂ) (composite (rung k) (halfReturns σ) t))
      atTop (𝓝 (∑ p ∈ rung k, (((p : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ))) :=
  RET.Convergence.TheHalfReturnsSquareToTheFullReturns.the_half_returns_square_to_the_full_returns σ
    (rung k) (fun p hp => (mem_rung.mp hp).1)

#print axioms the_rungs_are_disjoint
#print axioms every_prime_lies_in_a_rung
#print axioms each_rung_squares_to_its_full_returns

end RET.Convergence.TheHalfReturnsByRung
