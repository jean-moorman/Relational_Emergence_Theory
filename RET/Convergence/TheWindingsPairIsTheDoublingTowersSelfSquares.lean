/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWindingsPairIsTheDoublingTowersSelfSquares — the deck sum read on a pair of windings at one scale
  splits by the parity of the pair into the doubled cover's deck sum squared and the odd windings' sum
  squared; along the doubling tower it is the bedrock plus the odd windings' self-squares; and a pair at
  two scales is read through the scales' mediator as an even part plus an odd coupling of the pair's sum
  and difference

## §1 — the parity split

With `θ = heatTrace` and `θ_odd x = Σₖ e^{−π(2k+1)²x/2}`: for `x > 0`,

  > `θ(x)² = θ(2x)² + θ_odd(x)²` (`the_pair_of_windings_splits_by_parity`).

The pair `(m, n)` is re-read as `(m + n, m − n)`; pairs with `m + n` even are `(j + k, j − k)` and those
with `m + n` odd are `(j + k + 1, j − k)`, and `m² + n²` is `2j² + 2k²` or `((2j+1)² + (2k+1)²)/2`.

## §2 — the doubling tower

`θ(y) → 1` as `y → ∞` (`heatTrace_tendsto_one`), and telescoping the parity split along `2ᵏx` gives

  > `HasSum (fun k => θ_odd(2ᵏ x)²) (θ(x)² − 1)` (`the_pair_of_windings_is_the_doubling_towers_self_squares`).

## §3 — a pair at two scales, through their mediator

For `x, y > 0` and `β = ½ log(x/y)`:

  > `m² x + n² y = √(xy) · (cosh β · ((m+n)² + (m−n)²)/2 + sinh β · (m+n)(m−n))`
  > (`the_separated_pair_is_mediated_plus_coupled`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldAtTheJointNode
import Mathlib

namespace RET.Convergence.TheWindingsPairIsTheDoublingTowersSelfSquares

open Real Filter Topology
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (heatTrace heatTrace_eq_int_sum)

/-- The odd windings' deck sum. -/
noncomputable def oddDeckSum (x : ℝ) : ℝ := ∑' k : ℤ, Real.exp (-π * (2 * (k : ℝ) + 1) ^ 2 * x / 2)

/-! ## §1 — the parity split -/

theorem summable_windings {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * x)) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel 0 hx).summable
  simpa using h

theorem summable_odd_windings {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℤ => Real.exp (-π * (2 * (k : ℝ) + 1) ^ 2 * x / 2)) := by
  have h := (HurwitzZeta.hasSum_int_evenKernel (1 / 2) (by positivity : (0 : ℝ) < 2 * x)).summable
  refine h.congr fun k => ?_
  congr 1; ring

theorem summable_norm_of_pos {f : ℤ → ℝ} (hf : Summable f) (hpos : ∀ n, 0 ≤ f n) :
    Summable (fun n => ‖f n‖) :=
  hf.congr fun n => (Real.norm_of_nonneg (hpos n)).symm

/-- The pairs `(m, n)` with `m + n` even. -/
def EvenPairs : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 2 = 0}

/-- `(j, k) ↦ (j + k, j − k)`, onto the even pairs. -/
def toEven (q : ℤ × ℤ) : EvenPairs := ⟨(q.1 + q.2, q.1 - q.2), by simp [EvenPairs]; omega⟩

/-- `(j, k) ↦ (j + k + 1, j − k)`, onto the odd pairs. -/
def toOdd (q : ℤ × ℤ) : (EvenPairsᶜ : Set (ℤ × ℤ)) :=
  ⟨(q.1 + q.2 + 1, q.1 - q.2), by simp [EvenPairs]; omega⟩

theorem toEven_bijective : Function.Bijective toEven := by
  constructor
  · rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [toEven, Subtype.mk.injEq, Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨⟨m, n⟩, hp⟩
    simp only [EvenPairs, Set.mem_setOf_eq] at hp
    refine ⟨((m + n) / 2, (m - n) / 2), ?_⟩
    simp only [toEven, Subtype.mk.injEq, Prod.mk.injEq]
    omega

theorem toOdd_bijective : Function.Bijective toOdd := by
  constructor
  · rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [toOdd, Subtype.mk.injEq, Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨⟨m, n⟩, hp⟩
    simp only [EvenPairs, Set.mem_compl_iff, Set.mem_setOf_eq] at hp
    refine ⟨((m + n - 1) / 2, (m - n - 1) / 2), ?_⟩
    simp only [toOdd, Subtype.mk.injEq, Prod.mk.injEq]
    omega

/-- **F — THE PAIR OF WINDINGS SPLITS BY PARITY.** -/
theorem the_pair_of_windings_splits_by_parity {x : ℝ} (hx : 0 < x) :
    heatTrace x ^ 2 = heatTrace (2 * x) ^ 2 + oddDeckSum x ^ 2 := by
  set f : ℤ → ℝ := fun n => Real.exp (-π * (n : ℝ) ^ 2 * x)
  set g : ℤ → ℝ := fun n => Real.exp (-π * (n : ℝ) ^ 2 * (2 * x))
  set h : ℤ → ℝ := fun k => Real.exp (-π * (2 * (k : ℝ) + 1) ^ 2 * x / 2)
  have hf := summable_norm_of_pos (summable_windings hx) (fun n => (Real.exp_pos _).le)
  have hg := summable_norm_of_pos (summable_windings (by positivity : (0 : ℝ) < 2 * x))
    (fun n => (Real.exp_pos _).le)
  have hh := summable_norm_of_pos (summable_odd_windings hx) (fun n => (Real.exp_pos _).le)
  set F : ℤ × ℤ → ℝ := fun p => f p.1 * f p.2
  have hF : Summable F := (summable_mul_of_summable_norm hf hf)
  have hsq : heatTrace x ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [heatTrace_eq_int_sum, sq, tsum_mul_tsum_of_summable_norm hf hf]
  have hsplit := Summable.tsum_add_tsum_compl (f := F) (s := EvenPairs) (hF.subtype _) (hF.subtype _)
  have heven : ∑' p : EvenPairs, F p = heatTrace (2 * x) ^ 2 := by
    rw [← Equiv.tsum_eq (Equiv.ofBijective toEven toEven_bijective), heatTrace_eq_int_sum, sq,
      tsum_mul_tsum_of_summable_norm hg hg]
    congr 1; funext q
    simp only [F, f, Equiv.ofBijective_apply, toEven, ← Real.exp_add]
    congr 1; push_cast; ring
  have hodd : ∑' p : (EvenPairsᶜ : Set (ℤ × ℤ)), F p = oddDeckSum x ^ 2 := by
    rw [← Equiv.tsum_eq (Equiv.ofBijective toOdd toOdd_bijective), oddDeckSum, sq,
      tsum_mul_tsum_of_summable_norm hh hh]
    congr 1; funext q
    simp only [F, f, Equiv.ofBijective_apply, toOdd, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hsq, ← hsplit, heven, hodd]

/-! ## §2 — the doubling tower -/

theorem heatTrace_eq_one_add_two_omega (y : ℝ) :
    heatTrace y = 1 + 2 * RET.Convergence.TheFoldAtTheJointNode.omega y := by
  unfold RET.Convergence.TheFoldAtTheJointNode.omega; ring

/-- **F — the deck sum tends to the bedrock as the scale grows.** -/
theorem heatTrace_tendsto_one : Tendsto heatTrace atTop (𝓝 1) := by
  set C : ℝ := ∑' n : ℕ, Real.exp (-π * (n : ℝ) ^ 2)
  have hC : Summable (fun n : ℕ => Real.exp (-π * (n : ℝ) ^ 2)) := by
    have := (summable_windings one_pos).comp_injective Nat.cast_injective
    simpa [Function.comp_def] using this
  -- for `y ≥ 1`, `0 ≤ ω y ≤ C e^{−π y}`
  have hbound : ∀ y : ℝ, 1 ≤ y →
      0 ≤ RET.Convergence.TheFoldAtTheJointNode.omega y ∧
      RET.Convergence.TheFoldAtTheJointNode.omega y ≤ C * Real.exp (-π * y) := by
    intro y hy
    have hs := RET.Convergence.TheFoldAtTheJointNode.omega_hasSum (by linarith : (0 : ℝ) < y)
    refine ⟨hs.nonneg fun n => (Real.exp_pos _).le, ?_⟩
    rw [← hs.tsum_eq, ← tsum_mul_right]
    refine hs.summable.tsum_le_tsum (fun n => ?_) (hC.mul_right _)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    have key : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * y - (n : ℝ) ^ 2 - y := by
      nlinarith [mul_nonneg (mul_nonneg hn hn) (by linarith : (0 : ℝ) ≤ y - 1),
        mul_nonneg hn (by linarith : (0 : ℝ) ≤ y)]
    nlinarith [mul_nonneg hpi.le key]
  have hω : Tendsto RET.Convergence.TheFoldAtTheJointNode.omega atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ => C * Real.exp (-π * y)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -π < 0)))
      simpa using this.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with y hy using (hbound y hy).1
    · filter_upwards [eventually_ge_atTop 1] with y hy using (hbound y hy).2
  have h2 := (hω.const_mul 2).const_add 1
  simp only [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact (heatTrace_eq_one_add_two_omega y).symm

/-- The telescoped parity split. -/
theorem partial_tower {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ Finset.range N, oddDeckSum (2 ^ k * x) ^ 2 = heatTrace x ^ 2 - heatTrace (2 ^ N * x) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h := the_pair_of_windings_splits_by_parity (by positivity : (0 : ℝ) < 2 ^ N * x)
    rw [show 2 * (2 ^ N * x) = 2 ^ (N + 1) * x by ring] at h
    linarith

/-- **F — THE PAIR OF WINDINGS IS THE DOUBLING TOWER'S SELF-SQUARES**, over the bedrock. -/
theorem the_pair_of_windings_is_the_doubling_towers_self_squares {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => oddDeckSum (2 ^ k * x) ^ 2) (heatTrace x ^ 2 - 1) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _)]
  simp_rw [partial_tower hx]
  have hlim : Tendsto (fun N : ℕ => heatTrace (2 ^ N * x)) atTop (𝓝 1) :=
    heatTrace_tendsto_one.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hx)
  have := (hlim.pow 2).const_sub (heatTrace x ^ 2)
  simpa using this

/-! ## §3 — a pair at two scales, through their mediator -/

/-- **F — THE SEPARATED PAIR IS MEDIATED PLUS COUPLED.** -/
theorem the_separated_pair_is_mediated_plus_coupled {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m n : ℝ) :
    m ^ 2 * x + n ^ 2 * y =
      Real.sqrt (x * y) * (Real.cosh ((1 / 2) * Real.log (x / y)) * ((m + n) ^ 2 + (m - n) ^ 2) / 2 +
        Real.sinh ((1 / 2) * Real.log (x / y)) * ((m + n) * (m - n))) := by
  set s := Real.sqrt (x / y)
  set P := Real.sqrt (x * y)
  have hs : Real.exp ((1 / 2) * Real.log (x / y)) = s := by
    simp only [s]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hx hy)]; ring_nf
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hx hy)
  have hPs : P * s = x := by
    rw [← Real.sqrt_mul (mul_pos hx hy).le, show x * y * (x / y) = x ^ 2 by field_simp,
      Real.sqrt_sq hx.le]
  have hPs' : P * s⁻¹ = y := by
    rw [show s⁻¹ = Real.sqrt (y / x) by rw [← Real.sqrt_inv, inv_div],
      ← Real.sqrt_mul (mul_pos hx hy).le, show x * y * (y / x) = y ^ 2 by field_simp,
      Real.sqrt_sq hy.le]
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, hs]
  linear_combination (-(m ^ 2)) * hPs + (-(n ^ 2)) * hPs'

/-! ## §4 — capstone -/

/-- **Capstone — the pair of windings is the doubling tower's self-squares.** -/
theorem the_windings_pair_is_the_doubling_towers_self_squares :
    (∀ x : ℝ, 0 < x → heatTrace x ^ 2 = heatTrace (2 * x) ^ 2 + oddDeckSum x ^ 2) ∧
    (∀ x : ℝ, 0 < x → HasSum (fun k : ℕ => oddDeckSum (2 ^ k * x) ^ 2) (heatTrace x ^ 2 - 1)) ∧
    (∀ x y : ℝ, 0 < x → 0 < y → ∀ m n : ℝ, m ^ 2 * x + n ^ 2 * y =
      Real.sqrt (x * y) * (Real.cosh ((1 / 2) * Real.log (x / y)) * ((m + n) ^ 2 + (m - n) ^ 2) / 2 +
        Real.sinh ((1 / 2) * Real.log (x / y)) * ((m + n) * (m - n)))) :=
  ⟨fun _ hx => the_pair_of_windings_splits_by_parity hx,
   fun _ hx => the_pair_of_windings_is_the_doubling_towers_self_squares hx,
   fun _ _ hx hy m n => the_separated_pair_is_mediated_plus_coupled hx hy m n⟩

/-! ## Axiom footprint -/

#print axioms the_pair_of_windings_splits_by_parity
#print axioms heatTrace_tendsto_one
#print axioms the_pair_of_windings_is_the_doubling_towers_self_squares
#print axioms the_separated_pair_is_mediated_plus_coupled
#print axioms the_windings_pair_is_the_doubling_towers_self_squares

end RET.Convergence.TheWindingsPairIsTheDoublingTowersSelfSquares
