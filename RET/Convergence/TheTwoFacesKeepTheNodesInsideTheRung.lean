/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwoFacesKeepTheNodesInsideTheRung — composition-closure and the exchange, acting jointly on the total,
  keep every nontrivial node strictly inside the rung `0 < Re s < 1`, off both ends of Nothing's arrow; the
  closure is that they sit at the rung's midpoint

## §1 — the composition face: the self-composed weight is a square

Composition-closure makes the total's logarithm a sum over the covers; at height `t` each cover is read
by its winding `cos θ` and its doubled winding `cos 2θ`, the winding composed with itself. The weight
`3 + 4 cos θ + cos 2θ` is the square `2 (1 + cos θ)²` (`the_self_composed_weight_is_a_square`): the reinforcing
self-composition of the minimal binary's two modes. Its positivity is what forbids nodes on and beyond the
sink end (`the_sink_end_carries_no_node`, Mathlib's `riemannZeta_ne_zero_of_one_le_re`, proved by exactly
this positivity over the Euler product).

## §2 — the exchange face carries it to the source end

The exchange `s ↦ 1 − s` carries the sink end onto the source end: a node with `Re s ≤ 0` is a trivial node
(`the_source_end_carries_no_nontrivial_node`).

## §3 — jointly: the nodes are inside the rung

Every nontrivial node lies strictly between the arrow's ends (`the_nodes_are_inside_the_rung`), and the
closure is exactly that each sits at the rung's midpoint (`the_closure_is_the_midpoint_of_the_rung`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

open Complex

set_option linter.unusedVariables false

namespace RET.Convergence.TheTwoFacesKeepTheNodesInsideTheRung

/-! ## §1 — the composition face -/

/-- **F — THE SELF-COMPOSED WEIGHT IS A SQUARE.** `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)²`. -/
theorem the_self_composed_weight_is_a_square (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]; ring

theorem the_self_composed_weight_is_nonneg (θ : ℝ) :
    0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [the_self_composed_weight_is_a_square]; positivity

/-- **F — the sink end carries no node.** -/
theorem the_sink_end_carries_no_node {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-! ## §2 — the exchange face carries it to the source end -/

/-- **F — the source end carries no nontrivial node.** -/
theorem the_source_end_carries_no_nontrivial_node {s : ℂ} (hs : s.re ≤ 0) (h0 : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  by_contra htriv
  by_cases hsz : s = 0
  · rw [hsz, riemannZeta_zero] at h0; norm_num at h0
  set s' := 1 - s with hs'def
  have hs're : 1 ≤ s'.re := by rw [hs'def]; simp; linarith
  have hs'1 : s' ≠ 1 := by intro h1; apply hsz; rw [hs'def] at h1; linear_combination -h1
  have hs'n : ∀ n : ℕ, s' ≠ -n := by
    intro n hn
    have : s'.re = -(n : ℝ) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hFE := riemannZeta_one_sub hs'n hs'1
  have h1s : 1 - s' = s := by rw [hs'def]; ring
  rw [h1s, h0] at hFE
  have hz' := the_sink_end_carries_no_node hs're
  have hΓ := Complex.Gamma_ne_zero hs'n
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s') ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h2; exact absurd h2 (mul_ne_zero two_ne_zero hπ)
  have hcos : Complex.cos ((Real.pi : ℂ) * s' / 2) = 0 := by
    have := hFE.symm
    simp only [mul_eq_zero, two_ne_zero, hpow, hΓ, hz', or_false, false_or] at this
    exact this
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hs'k : s' = 2 * k + 1 := by
    have : s' * (Real.pi : ℂ) = (2 * k + 1) * (Real.pi : ℂ) := by linear_combination 2 * hk
    exact mul_right_cancel₀ hπ this
  have hsk : s = -2 * k := by
    have : s = 1 - s' := by rw [hs'def]; ring
    rw [this, hs'k]; ring
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hre : s.re = -2 * (k : ℝ) := by rw [hsk]; simp
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hk0)
    linarith
  · rw [hk0] at hsk; simp at hsk; exact hsz hsk
  · apply htriv
    refine ⟨(k - 1).toNat, ?_⟩
    have hnn : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hnn
      push_cast at this; exact this
    rw [hsk, hc]; ring

/-! ## §3 — jointly: the nodes are inside the rung -/

/-- **F — THE NODES ARE INSIDE THE RUNG.** Every nontrivial node lies strictly between the arrow's ends. -/
theorem the_nodes_are_inside_the_rung {s : ℂ} (h0 : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h; push Not at h
    exact htriv (the_source_end_carries_no_nontrivial_node h h0)
  · by_contra h; push Not at h
    exact the_sink_end_carries_no_node h h0

/-- **F — the closure is the midpoint of the rung.** -/
theorem the_closure_is_the_midpoint_of_the_rung :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 := by
  constructor
  · intro h s h0 hlo hhi
    refine h s h0 ?_ ?_
    · rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; positivity
      linarith
    · rintro rfl; simp at hhi
  · intro h s h0 htriv hs1
    obtain ⟨hlo, hhi⟩ := the_nodes_are_inside_the_rung h0 htriv
    exact h s h0 hlo hhi

#print axioms the_self_composed_weight_is_a_square
#print axioms the_source_end_carries_no_nontrivial_node
#print axioms the_nodes_are_inside_the_rung
#print axioms the_closure_is_the_midpoint_of_the_rung

end RET.Convergence.TheTwoFacesKeepTheNodesInsideTheRung
