/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDriftIsNoLowerThanTheWeld — the self-relation count's depth-½ singularity cannot come from a balance
  sitting below the weld, so the drift of the orientation's running balance is at least `½`

## §A — the orientation's reading composed with the whole is the self-relations' reading

On `Re s > 1`, `L(λ, s) · ζ(s) = ζ(2s)` (`orientation_LSeries_mul_zeta`): the orientation composed with the
whole (`λ ∗ 1`) is the indicator of the self-composed covers (§2 of `TheDriftReturnsToTheWeld`), and the
self-composed covers' L-series is `ζ(2s)` (`squares_LSeries`).

## §B — the continuation through the running balance's Mellin transform

The running balance as a step function of the scale, `step t = L(⌊t⌋)`, vanishes below `1`. On `Re s > 1`,
`L(λ, s) = s · ∫_{t > 1} step(t) t^{−s−1} dt` (Abel summation, `LSeries_eq_integral`), which is
`G(s) := s · mellin step (−s)` (`integral_eq_mellin`, `G_eq_LSeries`). If the balance is `O(N^σ)`, the
Mellin transform is differentiable wherever `Re s > σ` (`G_differentiableAt`).

## §C–D — the self-relation count's singularity has nowhere to come from

On the convex open region `V = {Re s > ½, Im s > 0}` — avoiding the pole at `1`, touching `½` —
`G(s) ζ(s) = ζ(2s)` by the identity theorem. Approaching `½` inside `V`, `(2s − 1) ζ(2s) → 1` (the residue of
the self-relation count's L-series, `ζ(2s)`, at the weld), while `(2s − 1) G(s) ζ(s) → 0` when `σ < ½`
(`G` and `ζ` are finite at `½`). So no depth below the weld bounds the drift
(`not_driftBound_below_the_weld`), and `½ ≤ driftDepth` (`the_drift_is_no_lower_than_the_weld`).

With `TheDriftReturnsToTheWeld` §8: `driftDepth = ½ ↔ ∀ ε > 0, M = O(N^{½+ε})`
(`the_drift_is_at_the_weld_iff`), so step 3's hypothesis is exactly the self-relation-free balance at the
weld (`the_drift_returns_into_the_ambient_iff_the_free_balance_is_at_the_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheDriftReturnsToTheWeld

open ArithmeticFunction Finset Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Omega ArithmeticFunction.zeta LSeries.notation

set_option linter.unusedVariables false

namespace RET.Convergence.TheDriftIsNoLowerThanTheWeld

open RET.Convergence.TheDriftReturnsToTheWeld

/-- The running balance (named here to avoid the `L`-series notation). -/
abbrev bal (n : ℕ) : ℤ := RET.Convergence.TheDriftReturnsToTheWeld.L n

/-- The orientation, as a complex sequence. -/
noncomputable def lam (n : ℕ) : ℂ := ((orient n : ℤ) : ℂ)

/-- The indicator of the self-composed covers. -/
noncomputable def sq (n : ℕ) : ℂ := if n ≠ 0 ∧ IsSquare n then 1 else 0

theorem norm_lam_le (n : ℕ) : ‖lam n‖ ≤ 1 := by
  unfold lam
  rcases eq_or_ne n 0 with rfl | hn
  · simp [orient]
  · rcases orient_sq hn with h | h <;> simp [h]

theorem lam_LSeriesSummable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable lam s :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨1, fun n _ => by simpa using norm_lam_le n⟩

/-- **F — the orientation composed with the whole is the self-relations' indicator.** -/
theorem lam_convolution_zeta : lam ⍟ ↗ζ = sq := by
  classical
  funext n
  rw [LSeries.convolution_def]
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sq]
  have h1 : ∑ p ∈ n.divisorsAntidiagonal, lam p.1 * ((ζ p.2 : ℕ) : ℂ)
      = ∑ d ∈ n.divisors, lam d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => lam a * ((ζ b : ℕ) : ℂ))]
    refine sum_congr rfl fun d hd => ?_
    have : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    simp [zeta_apply, this]
  rw [h1]
  have h2 : ∑ d ∈ n.divisors, lam d = (((orient * (ζ : ArithmeticFunction ℤ)) n : ℤ) : ℂ) := by
    rw [coe_mul_zeta_apply]; simp [lam]
  rw [h2, orient_zeta_apply hn, sq]
  simp only [even_factorization_iff_isSquare hn, hn, ne_eq, not_false_eq_true, true_and]
  split_ifs <;> simp

/-- **F — the self-composed covers' L-series is `ζ(2s)`.** -/
theorem squares_LSeries {s : ℂ} (hs : 1 < s.re) : LSeries sq s = riemannZeta (2 * s) := by
  classical
  have h2 : 1 < (2 * s).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2, LSeries]
  have hinj : Function.Injective (fun k : ℕ => (k + 1) ^ 2) := by
    intro a b h; simpa using h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    have hne : (k + 1) ^ 2 ≠ 0 := by positivity
    rw [LSeries.term_of_ne_zero hne, sq, if_pos ⟨hne, ⟨k + 1, by ring⟩⟩]
    have hc := natCast_cpow_natCast_mul (k + 1) 2 s
    push_cast at hc ⊢
    rw [hc]
  · intro n hn
    rw [Function.mem_support] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    rw [LSeries.term_of_ne_zero hn0, sq] at hn
    split_ifs at hn with hsq
    · obtain ⟨-, r, rfl⟩ := hsq
      have hr : r ≠ 0 := by rintro rfl; simp at hn0
      exact ⟨r - 1, by show (r - 1 + 1) ^ 2 = r * r; rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr)]; ring⟩
    · simp at hn

/-- **F — on `Re s > 1`, the orientation's L-series times `ζ(s)` is `ζ(2s)`.** -/
theorem orientation_LSeries_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries lam s * riemannZeta s = riemannZeta (2 * s) := by
  rw [← LSeries_zeta_eq_riemannZeta hs, ← LSeries_convolution' (lam_LSeriesSummable hs)
    (LSeriesSummable_zeta_iff.mpr hs), lam_convolution_zeta, squares_LSeries hs]

/-! ## §B — the running balance's step function and the continuation through its Mellin transform -/

/-- The running balance as a step function of the scale. -/
noncomputable def step (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, lam k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Icc 1 n = Ioc 0 n := by ext; simp; omega

theorem sum_Icc_lam (n : ℕ) : ∑ k ∈ Icc 1 n, lam k = ((bal n : ℤ) : ℂ) := by
  rw [Icc_one_eq_Ioc_zero]; unfold bal RET.Convergence.TheDriftReturnsToTheWeld.L lam; push_cast; rfl

theorem step_eq_L (t : ℝ) : step t = ((bal ⌊t⌋₊ : ℤ) : ℂ) := sum_Icc_lam _

theorem step_zero_of_lt_one {t : ℝ} (ht : t < 1) : step t = 0 := by
  unfold step; rw [Nat.floor_eq_zero.mpr ht]; simp

theorem norm_L_le {σ C : ℝ} (hσ0 : 0 ≤ σ) (hC : ∀ N : ℕ, 1 ≤ N → |(bal N : ℝ)| ≤ C * (N : ℝ) ^ σ)
    {x : ℝ} (hx : 1 ≤ x) : ‖((bal ⌊x⌋₊ : ℤ) : ℂ)‖ ≤ C * x ^ σ := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hC0 : 0 ≤ C := driftBound_C_nonneg hC
  rw [Complex.norm_intCast]
  refine (hC _ hfl).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le (by linarith)) hσ0

theorem step_isBigO {σ : ℝ} (h : DriftBound σ) (hσ0 : 0 ≤ σ) :
    step =O[atTop] (fun t : ℝ => t ^ σ) := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [step_eq_L, Real.norm_of_nonneg (by positivity)]
  exact norm_L_le hσ0 hC ht

theorem partial_isBigO {σ : ℝ} (h : DriftBound σ) (hσ0 : 0 ≤ σ) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, lam k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ σ) := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_Icc_lam, Real.norm_of_nonneg (by positivity)]
  have := norm_L_le hσ0 hC (x := n) (by exact_mod_cast hn)
  simpa using this

theorem LSeries_eq_integral {σ : ℝ} (h : DriftBound σ) (hσ0 : 0 ≤ σ) {s : ℂ} (hσs : σ < s.re)
    (hs : 1 < s.re) :
    LSeries lam s = s * ∫ t in Set.Ioi (1 : ℝ), step t * (t : ℂ) ^ (-(s + 1)) :=
  LSeries_eq_mul_integral lam hσ0 hσs (lam_LSeriesSummable hs) (partial_isBigO h hσ0)

theorem integral_eq_mellin (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), step t * (t : ℂ) ^ (-(s + 1)) = mellin step (-s) := by
  unfold mellin
  have hsub : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • step t
      = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) • step t := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_diff_eq_zero
      measurableSet_Ioi.nullMeasurableSet (Set.Ioi_subset_Ioi zero_le_one) ?_
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem MeasureTheory.volume] with x hx hmem
    have hx1 : x ≠ 1 := by simpa using hx
    have hle : x ≤ 1 := not_lt.mp hmem.2
    rw [step_zero_of_lt_one (lt_of_le_of_ne hle hx1), smul_zero]
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, mul_comm, show -s - 1 = -(s + 1) by ring]

theorem step_locallyIntegrableOn : MeasureTheory.LocallyIntegrableOn step (Set.Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc lam (m := 1) (le_refl (0 : ℝ))
    (g := fun _ => (1 : ℂ)) ((MeasureTheory.locallyIntegrable_const 1).locallyIntegrableOn _)
  simp only [one_mul] at h
  exact h.mono_set Set.Ioi_subset_Ici_self

/-- The continuation: `G(s) = s · mellin step (−s)`. -/
noncomputable def G (s : ℂ) : ℂ := s * mellin step (-s)

theorem G_differentiableAt {σ : ℝ} (h : DriftBound σ) (hσ0 : 0 ≤ σ) {s : ℂ} (hs : σ < s.re) :
    DifferentiableAt ℂ G s := by
  have hbot : step =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have : step =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact step_zero_of_lt_one ht.2
    exact this.trans_isBigO (isBigO_zero _ _)
  have hm : DifferentiableAt ℂ (mellin step) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -σ) (b := -s.re - 1) step_locallyIntegrableOn
      (by simpa using step_isBigO h hσ0) (by simp; linarith) hbot (by simp)
  show DifferentiableAt ℂ (fun z => z * mellin step (-z)) s
  exact differentiableAt_id.mul (hm.comp (f := fun z : ℂ => -z) s differentiableAt_id.neg)

theorem G_eq_LSeries {σ : ℝ} (h : DriftBound σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {s : ℂ} (hs : 1 < s.re) :
    G s = LSeries lam s := by
  rw [LSeries_eq_integral h hσ0 (by linarith) hs, integral_eq_mellin]; rfl

/-! ## §C–D — continued to the weld, the self-relation count's singularity has nowhere to come from -/

/-- The region `Re s > ½, Im s > 0`: convex, open, avoiding the pole at `1`, touching `½`. -/
def V : Set ℂ := {s | 1 / 2 < s.re} ∩ {s | 0 < s.im}

theorem V_isOpen : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem V_convex : Convex ℝ V := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)

theorem ne_one_of_mem_V {s : ℂ} (hs : s ∈ V) : s ≠ 1 := by
  rintro rfl; have := hs.2; simp at this

theorem two_mul_ne_one_of_mem_V {s : ℂ} (hs : s ∈ V) : 2 * s ≠ 1 := by
  intro h1; have := congrArg Complex.im h1; simp at this; have h2 : 0 < s.im := hs.2; linarith

theorem half_mem_closure_V : (1 / 2 : ℂ) ∈ closure V := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨1 / 2 + ((ε / 4 : ℝ) : ℂ) + ((ε / 4 : ℝ) : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · show (1 : ℝ) / 2 < _; simp; linarith
  · show (0 : ℝ) < _; simp; linarith
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_le_abs_re_add_abs_im _) ?_
    simp
    rw [abs_of_pos (by linarith : (0 : ℝ) < ε / 4)]
    linarith

/-- **F — NO DEPTH BELOW THE WELD BOUNDS THE DRIFT.** If the running balance were `O(N^σ)` with `σ < ½`,
the orientation's L-series would continue past the weld, and the identity `L(λ, s) ζ(s) = ζ(2s)` would
carry the self-relation count's singularity at `s = ½` into a function finite there. -/
theorem not_driftBound_below_the_weld {σ : ℝ} (hσ : σ < 1 / 2) : ¬ DriftBound σ := by
  intro h
  have hσ0 := driftBound_nonneg h
  have hG : ∀ s : ℂ, σ < s.re → DifferentiableAt ℂ G s := fun s hs => G_differentiableAt h hσ0 hs
  -- §C: the identity on `V`
  have hΦ : AnalyticOnNhd ℂ (fun s => G s * riemannZeta s) V :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      ((hG s (by have h1 : 1 / 2 < s.re := hs.1; linarith)).mul
        (differentiableAt_riemannZeta (ne_one_of_mem_V hs))).differentiableWithinAt) V_isOpen
  have hΨ : AnalyticOnNhd ℂ (fun s => riemannZeta (2 * s)) V :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      ((differentiableAt_riemannZeta (two_mul_ne_one_of_mem_V hs)).comp (f := fun z : ℂ => 2 * z) s
        ((differentiableAt_const 2).mul differentiableAt_id)).differentiableWithinAt) V_isOpen
  have hz0 : (2 + I : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩ <;> show (_ : ℝ) < _ <;> simp <;> norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 + I : ℂ), G z * riemannZeta z = riemannZeta (2 * z) := by
    have hev : ∀ᶠ z in 𝓝 (2 + I : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact ((hev.filter_mono nhdsWithin_le_nhds).mono fun z hz => by
      rw [G_eq_LSeries h hσ0 (by linarith) hz, orientation_LSeries_mul_zeta hz]).frequently
  have hEq := hΦ.eqOn_of_preconnected_of_frequently_eq hΨ V_convex.isPreconnected hz0 hfreq
  -- §D: the limits at the weld
  haveI : (𝓝[V] (1 / 2 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp half_mem_closure_V
  have hT1 : Tendsto (fun s : ℂ => (2 * s - 1) * riemannZeta (2 * s)) (𝓝[V] (1 / 2)) (𝓝 1) := by
    have h2 : Tendsto (fun s : ℂ => 2 * s) (𝓝[V] (1 / 2)) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℂ => 2 * s) (𝓝 (1 / 2)) (𝓝 (2 * (1 / 2))) :=
          (continuous_const.mul continuous_id).tendsto _
        rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact two_mul_ne_one_of_mem_V hs
    exact riemannZeta_residue_one.comp h2
  have hT2 : Tendsto (fun s : ℂ => (2 * s - 1) * (G s * riemannZeta s)) (𝓝[V] (1 / 2)) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℂ => (2 * s - 1) * (G s * riemannZeta s)) (1 / 2) :=
      (((continuous_const.mul continuous_id).sub continuous_const).continuousAt).mul
        ((hG _ (by norm_num; linarith)).continuousAt.mul
          (differentiableAt_riemannZeta (by norm_num)).continuousAt)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := V))
    convert this using 2
    norm_num
  have hT1' : Tendsto (fun s : ℂ => (2 * s - 1) * (G s * riemannZeta s)) (𝓝[V] (1 / 2)) (𝓝 1) := by
    refine hT1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := hEq hs
    simp only at this
    rw [this]
  exact one_ne_zero (tendsto_nhds_unique hT1' hT2)

/-- **F — THE DRIFT IS NO LOWER THAN THE WELD.** -/
theorem the_drift_is_no_lower_than_the_weld : 1 / 2 ≤ driftDepth :=
  le_csInf TheDriftReturnsToTheWeld.nonempty fun _ hσ =>
    le_of_not_gt fun hlt => not_driftBound_below_the_weld hlt hσ

/-- **F — the drift is at the weld exactly when the self-relation-free balance is.** -/
theorem the_drift_is_at_the_weld_iff :
    driftDepth = 1 / 2 ↔ ∀ ε > 0, BoundedAtDepth M (1 / 2 + ε) :=
  ⟨fun h => the_drift_is_at_the_weld_iff_the_free_balance_is.mp h.le,
   fun h => le_antisymm (the_drift_is_at_the_weld_iff_the_free_balance_is.mpr h)
     the_drift_is_no_lower_than_the_weld⟩

/-- **F — step 3's hypothesis, exactly.** The drift returns into the ambient exactly when the
self-relation-free balance is at the weld. -/
theorem the_drift_returns_into_the_ambient_iff_the_free_balance_is_at_the_weld (t : ℝ) :
    TheTotalsZeroIsTheClosure.ReturnsIntoTheAmbient (driftContent t) ↔
      ∀ ε > 0, BoundedAtDepth M (1 / 2 + ε) :=
  (returning_into_the_ambient_iff_drift_at_the_weld t).trans the_drift_is_at_the_weld_iff

#print axioms orientation_LSeries_mul_zeta
#print axioms not_driftBound_below_the_weld
#print axioms the_drift_is_no_lower_than_the_weld
#print axioms the_drift_returns_into_the_ambient_iff_the_free_balance_is_at_the_weld

end RET.Convergence.TheDriftIsNoLowerThanTheWeld
