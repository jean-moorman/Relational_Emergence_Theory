/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLiteralPresentationIsCompositionClosed — a presentation of the loop's self-covers that is closed
  under composition has no nodes on the whole right half-plane; a presentation truncated by size is
  not closed, and its nodes need not be on the weld

## Presentations and closure

The self-covers compose multiplicatively, `frob a ∘ frob b = frob (a·b)`
(`TheLoopsSelfRelationsAreThePrimes`). A set of covers is **composition-closed** when it contains the
composite of any two of its members (`CompositionClosed`). The whole cover monoid is closed
(`all_covers_closed`), and so is the set of covers built from the prime covers below `P` — the
`P`-smooth numbers (`smooth_covers_closed`). Truncating by size is not closed: `{1, …, N}` contains `2`
and `N` but not `2N` (`size_truncation_not_closed`).

## The closed presentations have no nodes

For the `P`-smooth covers, each read at `s` as `n^{−s}`, the presentation converges absolutely and
equals the finite product over the prime covers below `P` of `(1 − p^{−s})⁻¹`
(`closed_presentation_is_the_euler_product`), on the whole half-plane `Re s > 0`. Each prime cover's
reading has modulus `p^{−Re s} < 1` there (`prime_cover_reading_lt_one`), so no factor vanishes, and
the presentation has **no node** anywhere on `Re s > 0` (`closed_presentation_has_no_nodes`) — the
critical strip included.

## A size-truncated presentation has nodes, and not on the weld

The stage `{1, 2}` reads `1 + 2^{−s}`. It vanishes exactly when `s · log 2 = −(2n+1) π i` for an integer
`n` (`two_stage_nodes_iff`), so every node is on the source line `Re s = 0`
(`two_stage_nodes_on_the_source_line`), not on the weld. The stage is not closed: `2 · 2 = 4` is
missing.

## Closure and nodes

Composition-closed presentations produce no nodes on `Re s > 0`; a presentation truncated by size breaks
closure and produces nodes off the weld. The presentation of the whole — every cover, closed under
composition — is the total.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheLoopsSelfRelationsAreThePrimes
import Mathlib

namespace RET.Convergence.TheLiteralPresentationIsCompositionClosed

open Complex

/-! ## §1 — presentations and closure under composition -/

/-- A set of self-covers is **composition-closed** when it contains the composite of any two members. -/
def CompositionClosed (S : Set ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

/-- **F — the whole cover monoid is closed.** -/
theorem all_covers_closed : CompositionClosed {n : ℕ | n ≠ 0} :=
  fun _ ha _ hb => Nat.mul_ne_zero ha hb

/-- **F — the covers built from the prime covers below `P` are closed.** -/
theorem smooth_covers_closed (P : ℕ) : CompositionClosed (Nat.smoothNumbers P) :=
  fun _ ha _ hb => Nat.mul_mem_smoothNumbers ha hb

/-- **F — a size truncation is not closed.** `{1, …, N}` for `N ≥ 2` contains `2` and `N` but not `2N`. -/
theorem size_truncation_not_closed (N : ℕ) (hN : 2 ≤ N) :
    ¬ CompositionClosed {n : ℕ | 1 ≤ n ∧ n ≤ N} := by
  intro h
  have := h 2 ⟨by norm_num, hN⟩ N ⟨by omega, le_refl N⟩
  exact absurd this.2 (by omega)

/-! ## §2 — the closed presentations have no nodes -/

/-- **F — a prime cover's reading has modulus `< 1` on the right half-plane.** -/
theorem prime_cover_reading_lt_one {s : ℂ} (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- The cover reading `n ↦ n^{−s}` as a multiplicative map. -/
noncomputable def coverReading {s : ℂ} (hs : 0 < s.re) : ℕ →* ℂ :=
  (riemannZetaSummandHom (s := s) (by intro h; rw [h] at hs; simp at hs)).toMonoidHom

theorem coverReading_apply {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    coverReading hs n = (n : ℂ) ^ (-s) := rfl

/-- **F — THE CLOSED PRESENTATION IS THE EULER PRODUCT.** On `Re s > 0`, the presentation of the
`P`-smooth covers converges absolutely and equals the product over the prime covers below `P`. -/
theorem closed_presentation_is_the_euler_product {s : ℂ} (hs : 0 < s.re) (P : ℕ) :
    Summable (fun m : Nat.smoothNumbers P => ‖(m : ℂ) ^ (-s)‖) ∧
      HasSum (fun m : Nat.smoothNumbers P => (m : ℂ) ^ (-s))
        (∏ p ∈ P.primesBelow, (1 - (p : ℂ) ^ (-s))⁻¹) :=
  EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := coverReading hs) (fun hp => prime_cover_reading_lt_one hs hp) P

/-- **F — THE CLOSED PRESENTATION HAS NO NODES** anywhere on `Re s > 0`. -/
theorem closed_presentation_has_no_nodes {s : ℂ} (hs : 0 < s.re) (P : ℕ) :
    ∑' m : Nat.smoothNumbers P, (m : ℂ) ^ (-s) ≠ 0 := by
  rw [(closed_presentation_is_the_euler_product hs P).2.tsum_eq]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => inv_ne_zero ?_
  have hlt := prime_cover_reading_lt_one hs (Nat.prime_of_mem_primesBelow hp)
  intro h
  have : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  rw [this, norm_one] at hlt
  exact lt_irrefl _ hlt

/-! ## §3 — a size-truncated presentation has nodes, and not on the weld -/

theorem two_cpow_neg (s : ℂ) :
    (2 : ℂ) ^ (-s) = Complex.exp (-(s * (Real.log 2 : ℂ))) := by
  have := RET.Convergence.DynamicalZetaFromPrimeOrbits.natCast_cpow_eq_orbit_exp 2 two_ne_zero s
  simpa using this

/-- **F — the stage `{1, 2}` vanishes exactly on a lattice**: `1 + 2^{−s} = 0 ⟺ s · log 2 = −(2n+1)πi`. -/
theorem two_stage_nodes_iff (s : ℂ) :
    1 + (2 : ℂ) ^ (-s) = 0 ↔ ∃ n : ℤ, s * (Real.log 2 : ℂ) = -((2 * n + 1) * Real.pi * I) := by
  rw [two_cpow_neg]
  have key : 1 + Complex.exp (-(s * (Real.log 2 : ℂ))) = 0 ↔
      Complex.exp (-(s * (Real.log 2 : ℂ)) - Real.pi * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I]
    constructor
    · intro h; rw [div_neg, div_one]; linear_combination -h
    · intro h; rw [div_neg, div_one] at h; linear_combination -h
  rw [key, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination -hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linear_combination -hn⟩

/-- **F — every node of the stage `{1, 2}` is on the source line `Re s = 0`.** -/
theorem two_stage_nodes_on_the_source_line (s : ℂ) (h : 1 + (2 : ℂ) ^ (-s) = 0) : s.re = 0 := by
  obtain ⟨n, hn⟩ := (two_stage_nodes_iff s).mp h
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hre := congrArg Complex.re hn
  have h1 : (s * (Real.log 2 : ℂ)).re = s.re * Real.log 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2 : (-((2 * (n : ℂ) + 1) * (Real.pi : ℂ) * I)).re = 0 := by
    rw [show (2 * (n : ℂ) + 1) * (Real.pi : ℂ) * I = (((2 * n + 1) * Real.pi : ℝ) : ℂ) * I by
      push_cast; ring, Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im]
    norm_num
  rw [h1, h2] at hre
  rcases mul_eq_zero.mp hre with h | h
  · exact h
  · exact absurd h hl.ne'

/-- **F — the stage `{1, 2}` has nodes**: `s = −π i / log 2` is one. -/
theorem two_stage_has_a_node :
    1 + (2 : ℂ) ^ (-(-(Real.pi * I) / (Real.log 2 : ℂ))) = 0 := by
  have hl : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [two_stage_nodes_iff]
  exact ⟨0, by field_simp; push_cast; ring⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — THE LITERAL PRESENTATION IS COMPOSITION-CLOSED.**

(i) The whole cover monoid and the smooth covers are closed under composition; size truncations are not.
(ii) The closed presentation (smooth covers) equals the Euler product on `Re s > 0` and has no nodes there.
(iii) The size-truncated stage `{1, 2}` has nodes, all on the source line `Re s = 0`. -/
theorem the_literal_presentation_is_composition_closed :
    CompositionClosed {n : ℕ | n ≠ 0} ∧
    (∀ P : ℕ, CompositionClosed (Nat.smoothNumbers P)) ∧
    (∀ N : ℕ, 2 ≤ N → ¬ CompositionClosed {n : ℕ | 1 ≤ n ∧ n ≤ N}) ∧
    (∀ (s : ℂ), 0 < s.re → ∀ P : ℕ, ∑' m : Nat.smoothNumbers P, (m : ℂ) ^ (-s) ≠ 0) ∧
    (∃ s : ℂ, 1 + (2 : ℂ) ^ (-s) = 0) ∧
    (∀ s : ℂ, 1 + (2 : ℂ) ^ (-s) = 0 → s.re = 0) :=
  ⟨all_covers_closed, smooth_covers_closed, size_truncation_not_closed,
   fun _ hs P => closed_presentation_has_no_nodes hs P,
   ⟨_, two_stage_has_a_node⟩, two_stage_nodes_on_the_source_line⟩

/-! ## Axiom footprint -/

#print axioms all_covers_closed
#print axioms smooth_covers_closed
#print axioms size_truncation_not_closed
#print axioms prime_cover_reading_lt_one
#print axioms closed_presentation_is_the_euler_product
#print axioms closed_presentation_has_no_nodes
#print axioms two_stage_nodes_iff
#print axioms two_stage_nodes_on_the_source_line
#print axioms two_stage_has_a_node
#print axioms the_literal_presentation_is_composition_closed

end RET.Convergence.TheLiteralPresentationIsCompositionClosed
