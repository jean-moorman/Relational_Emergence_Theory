/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHalfReturnsSquareToTheFullReturns — averaged over the isometric register, with no phase privileged, the
  square of the half-returns' composite of windings is the full returns' radial composite; so on average the
  half-returns reach the weld, their mediator halving their radial reach

## §1 — composed windings, averaged over the heights

The winding of the cover `n` at height `t` is `e_n(t) = e^{−i t log n} = n^{−it}`. For a finite family of
covers with weights `a(n)`, the composite is `W(t) = ∑ a(n) e_n(t)`. Its square `W · W̄` pairs every cover with
every cover. A pair `(n, n)` is a winding composed with its own conjugate — a self-composition — and reads
`|a(n)|²` at every height; a pair `(m, n)` with `m ≠ n` reads the relative winding `(n/m)^{it}`, whose integral
over `[0, T]` is bounded by `2/|log n − log m|` at every `T` (`the_relative_winding_is_bounded`). So
`|∫₀ᵀ |W|² − T ∑ |a(n)|²| ≤ K` with `K` independent of `T` (`the_square_is_the_self_compositions`), and the mean
over the heights is the self-compositions' sum (`the_mean_square_is_the_self_compositions`).

## §2 — the half-returns square to the full returns

At depth `σ` the half-returns (the prime covers) carry `a(p) = p^{−σ}`; their self-compositions read
`p^{−2σ}` — the full returns, the doubled covers. The doubled covers' sums are bounded over all finite families
exactly when `σ > ½` (`the_full_returns_are_bounded_iff`, from `doubled_covers_summable_iff`): averaged over
the heights, the half-returns' composite reaches the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTotalsNodesAreBornInTheLimit

open Complex Filter Topology

set_option linter.unusedVariables false

namespace RET.Convergence.TheHalfReturnsSquareToTheFullReturns

/-! ## §1 — composed windings, averaged over the heights -/

/-- The winding of the cover `n` at height `t`: `e^{−i t log n}`. -/
noncomputable def winding (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * I * (Real.log n : ℂ))

/-- The composite of the covers in `S` with weights `a`. -/
noncomputable def composite (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ := ∑ n ∈ S, a n * winding n t

theorem winding_mul_conj (m n : ℕ) (t : ℝ) :
    winding m t * (starRingEnd ℂ) (winding n t)
      = Complex.exp (I * (((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ))) := by
  unfold winding
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem composite_mul_conj (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    composite S a t * (starRingEnd ℂ) (composite S a t)
      = ∑ m ∈ S, ∑ n ∈ S, a m * (starRingEnd ℂ) (a n)
          * Complex.exp (I * (((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ))) := by
  unfold composite
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← winding_mul_conj]; ring

/-- The integral of a relative winding over `[0, T]`. -/
noncomputable def pairIntegral (α T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, Complex.exp (I * ((α : ℂ) * (t : ℂ)))

theorem pairIntegral_zero (T : ℝ) : pairIntegral 0 T = T := by
  unfold pairIntegral; simp; first | simp [Complex.smul_re, Complex.smul_im] | (rw [← Complex.coe_smul]; simp) | exact Complex.real_smul.trans (mul_one _)

/-- **F — the relative winding is bounded**: for `α ≠ 0`, `‖∫₀ᵀ e^{iαt} dt‖ ≤ 2/|α|` at every `T`. -/
theorem the_relative_winding_is_bounded {α : ℝ} (hα : α ≠ 0) (T : ℝ) :
    ‖pairIntegral α T‖ ≤ 2 / |α| := by
  unfold pairIntegral
  have hc : I * (α : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hα)
  have h := integral_exp_mul_complex (a := 0) (b := T) hc
  simp_rw [← mul_assoc]
  rw [h]
  have hnT : ‖Complex.exp (I * (α : ℂ) * (T : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hn0 : ‖Complex.exp (I * (α : ℂ) * ((0 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hcn : ‖I * (α : ℂ)‖ = |α| := by simp
  rw [norm_div, hcn]
  apply div_le_div_of_nonneg_right _ (abs_nonneg α)
  calc ‖Complex.exp (I * (α : ℂ) * (T : ℂ)) - Complex.exp (I * (α : ℂ) * ((0 : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (I * (α : ℂ) * (T : ℂ))‖ + ‖Complex.exp (I * (α : ℂ) * ((0 : ℝ) : ℂ))‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [hnT, hn0]; norm_num

theorem integral_composite_sq (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, composite S a t * (starRingEnd ℂ) (composite S a t)
      = ∑ m ∈ S, ∑ n ∈ S, a m * (starRingEnd ℂ) (a n) * pairIntegral (Real.log n - Real.log m) T := by
  simp_rw [composite_mul_conj]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      unfold pairIntegral; exact intervalIntegral.integral_const_mul _ _
    · intro n _; apply Continuous.intervalIntegrable; fun_prop
  · intro m _
    apply Continuous.intervalIntegrable
    fun_prop

/-- The off-diagonal constant: independent of `T`. -/
noncomputable def offDiagonal (S : Finset ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ S.erase m, ‖a m‖ * ‖a n‖ * (2 / |Real.log n - Real.log m|)

/-- **F — THE SQUARE IS THE SELF-COMPOSITIONS.** For covers `n ≥ 1`:
`‖∫₀ᵀ |W|² − T ∑ |a(n)|²‖ ≤ K` with `K` independent of `T`. -/
theorem the_square_is_the_self_compositions (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) (T : ℝ) :
    ‖(∫ t in (0 : ℝ)..T, composite S a t * (starRingEnd ℂ) (composite S a t))
        - (T : ℂ) * ∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ)‖ ≤ offDiagonal S a := by
  rw [integral_composite_sq]
  have hsplit : ∀ m ∈ S, ∑ n ∈ S, a m * (starRingEnd ℂ) (a n) * pairIntegral (Real.log n - Real.log m) T
      = (T : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ)
        + ∑ n ∈ S.erase m, a m * (starRingEnd ℂ) (a n) * pairIntegral (Real.log n - Real.log m) T := by
    intro m hm
    rw [← Finset.add_sum_erase S _ hm, sub_self, pairIntegral_zero, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, add_sub_cancel_left]
  unfold offDiagonal
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hnm : n ≠ m := Finset.ne_of_mem_erase hn
  have hn1 := hS n (Finset.mem_of_mem_erase hn)
  have hm1 := hS m hm
  have hlog : Real.log n - Real.log m ≠ 0 := by
    intro h
    apply hnm
    have : Real.log n = Real.log m := by linarith
    have hpos : ∀ k : ℕ, 1 ≤ k → (0 : ℝ) < k := fun k hk => by exact_mod_cast hk
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.mpr (hpos n hn1)) (Set.mem_Ioi.mpr (hpos m hm1)) this
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (the_relative_winding_is_bounded hlog T) (by positivity)

/-- **F — THE MEAN SQUARE IS THE SELF-COMPOSITIONS.** Averaged over the heights, with no phase privileged,
the composite's square is the sum of the self-compositions. -/
theorem the_mean_square_is_the_self_compositions (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℂ) :
    Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T, composite S a t * (starRingEnd ℂ) (composite S a t))
      atTop (𝓝 (∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ))) := by
  set Sa := ∑ n ∈ S, ((‖a n‖ ^ 2 : ℝ) : ℂ)
  set K := offDiagonal S a
  have hK : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h := the_square_is_the_self_compositions S hS a T
  have heq : (1 / (T : ℂ)) * (∫ t in (0 : ℝ)..T, composite S a t * (starRingEnd ℂ) (composite S a t)) - Sa
      = (1 / (T : ℂ)) * ((∫ t in (0 : ℝ)..T, composite S a t * (starRingEnd ℂ) (composite S a t))
          - (T : ℂ) * Sa) := by
    field_simp
  rw [heq, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right h hT.le

/-! ## §2 — the half-returns square to the full returns -/

/-- The half-returns at depth `σ`: the prime covers with weights `p^{−σ}`. -/
noncomputable def halfReturns (σ : ℝ) (n : ℕ) : ℂ := ((n : ℝ) ^ (-σ) : ℝ)

theorem halfReturns_self_composition (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖halfReturns σ n‖ ^ 2 = (n : ℝ) ^ (-(2 * σ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold halfReturns
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul hn0.le]
  ring_nf

/-- **F — averaged over the heights, the half-returns' composite squares to the full returns'.** -/
theorem the_half_returns_square_to_the_full_returns (σ : ℝ) (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime) :
    Tendsto (fun T : ℝ => (1 / (T : ℂ)) *
        ∫ t in (0 : ℝ)..T, composite S (halfReturns σ) t * (starRingEnd ℂ) (composite S (halfReturns σ) t))
      atTop (𝓝 (∑ p ∈ S, (((p : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ))) := by
  have hS1 : ∀ n ∈ S, 1 ≤ n := fun n hn => (hS n hn).one_lt.le
  have h := the_mean_square_is_the_self_compositions S hS1 (halfReturns σ)
  have hsum : ∑ n ∈ S, ((‖halfReturns σ n‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ S, (((p : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun n hn => by rw [halfReturns_self_composition σ (hS1 n hn)]
  rwa [hsum] at h

/-- **F — THE FULL RETURNS ARE BOUNDED EXACTLY ABOVE THE WELD.** The doubled covers' sums over all finite
families of primes are bounded iff `σ > ½`. -/
theorem the_full_returns_are_bounded_iff (σ : ℝ) :
    (∃ B : ℝ, ∀ S : Finset Nat.Primes, ∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-(2 * σ)) ≤ B) ↔ 1 / 2 < σ := by
  rw [← RET.Convergence.TheTotalsNodesAreBornInTheLimit.doubled_covers_summable_iff σ]
  have hnn : ∀ p : Nat.Primes, 0 ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ)) := fun p => Real.rpow_nonneg (by positivity) _
  constructor
  · rintro ⟨B, hB⟩; exact summable_of_sum_le hnn hB
  · intro h; exact ⟨_, fun S => Summable.sum_le_tsum S (fun p _ => hnn p) h⟩

#print axioms the_relative_winding_is_bounded
#print axioms the_square_is_the_self_compositions
#print axioms the_mean_square_is_the_self_compositions
#print axioms the_half_returns_square_to_the_full_returns
#print axioms the_full_returns_are_bounded_iff

end RET.Convergence.TheHalfReturnsSquareToTheFullReturns
