/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFreeBalanceAtTheWeldIsTheRiemannHypothesis — if the self-relation-free balance sits at the weld, the
  completed whole's reading has no node off the weld: Mathlib's `RiemannHypothesis`

`TheDriftReturnsToTheWeld` and `TheDriftIsNoLowerThanTheWeld` reduce step 3's hypothesis — the drift returning
into the ambient — exactly to one statement about the self-relation-free balance `M`:

  `FreeBalanceAtTheWeld := ∀ ε > 0, BoundedAtDepth M (½ + ε)`.

This module carries that statement to Mathlib's `RiemannHypothesis`
(`riemannHypothesis_of_freeBalanceAtTheWeld`):

* **§1 — continuation.** If `M = O(N^σ)`, the self-relation-free orientation's L-series continues to
  `Re s > σ` through the Mellin transform of its step function (`H_differentiableAt`), agreeing with it on
  `Re s > 1` (`H_eq_LSeries`).
* **§2 — the inverse stays the inverse.** On `Re s > 1`, `H(s) ζ(s) = 1` (the self-relation-free orientation
  composed with the whole is the bedrock). By the identity theorem on the convex regions above and below the
  real axis, and by continuity onto it, `H(s) ζ(s) = 1` wherever `Re s > σ`, `s ≠ 1`
  (`H_mul_zeta_eq_one`); so `ζ` has no zero there (`zeta_ne_zero_of_freeBalance`).
* **§3 — the exchange.** The functional equation (the ends' exchange `s ↦ 1 − s`) carries every zero with
  `Re s < ½` to one with `Re(1 − s) > ½`, unless it is a trivial zero; so every nontrivial zero is on the
  weld.

The statement `FreeBalanceAtTheWeld` is the module's one premise, stated in RET's terms; this module adds no
other.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheDriftIsNoLowerThanTheWeld

open ArithmeticFunction Finset Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option linter.unusedVariables false

namespace RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis

open RET.Convergence.TheDriftReturnsToTheWeld
open RET.Convergence.TheDriftIsNoLowerThanTheWeld (Icc_one_eq_Ioc_zero)

/-- **The premise, in RET's terms**: the self-relation-free balance sits at the weld. -/
def FreeBalanceAtTheWeld : Prop := ∀ ε > 0, BoundedAtDepth M (1 / 2 + ε)

/-- The self-relation-free balance (named here to avoid clashing notation). -/
abbrev mbal (n : ℕ) : ℤ := RET.Convergence.TheDriftReturnsToTheWeld.M n

/-- The self-relation-free orientation, as a complex sequence. -/
noncomputable def muC (n : ℕ) : ℂ := ((moebius n : ℤ) : ℂ)

/-! ## §1 — continuation through the Mellin transform of the step function -/

noncomputable def stepM (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, muC k

theorem sum_Icc_muC (n : ℕ) : ∑ k ∈ Icc 1 n, muC k = ((mbal n : ℤ) : ℂ) := by
  rw [Icc_one_eq_Ioc_zero]; unfold mbal RET.Convergence.TheDriftReturnsToTheWeld.M muC; push_cast; rfl

theorem stepM_eq (t : ℝ) : stepM t = ((mbal ⌊t⌋₊ : ℤ) : ℂ) := sum_Icc_muC _

theorem stepM_zero_of_lt_one {t : ℝ} (ht : t < 1) : stepM t = 0 := by
  unfold stepM; rw [Nat.floor_eq_zero.mpr ht]; simp

theorem bound_C_nonneg {σ C : ℝ} (hC : ∀ N : ℕ, 1 ≤ N → |(mbal N : ℝ)| ≤ C * (N : ℝ) ^ σ) : 0 ≤ C := by
  have := hC 1 le_rfl; simp at this; linarith [abs_nonneg ((mbal 1 : ℤ) : ℝ)]

theorem norm_mbal_le {σ C : ℝ} (hσ0 : 0 ≤ σ) (hC : ∀ N : ℕ, 1 ≤ N → |(mbal N : ℝ)| ≤ C * (N : ℝ) ^ σ)
    {x : ℝ} (hx : 1 ≤ x) : ‖((mbal ⌊x⌋₊ : ℤ) : ℂ)‖ ≤ C * x ^ σ := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  rw [Complex.norm_intCast]
  refine (hC _ hfl).trans (mul_le_mul_of_nonneg_left ?_ (bound_C_nonneg hC))
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le (by linarith)) hσ0

theorem stepM_isBigO {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) :
    stepM =O[atTop] (fun t : ℝ => t ^ σ) := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [stepM_eq, Real.norm_of_nonneg (by positivity)]
  exact norm_mbal_le hσ0 hC ht

theorem partialM_isBigO {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) :
    (fun n : ℕ => ∑ k ∈ Icc 1 n, muC k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ σ) := by
  obtain ⟨C, hC⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_Icc_muC, Real.norm_of_nonneg (by positivity)]
  have := norm_mbal_le hσ0 hC (x := n) (by exact_mod_cast hn)
  simpa using this

theorem muC_LSeriesSummable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable muC s := by
  have : muC = fun n => ((μ n : ℤ) : ℂ) := rfl
  rw [this]; exact LSeriesSummable_moebius_iff.mpr hs

theorem integral_eq_mellinM (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), stepM t * (t : ℂ) ^ (-(s + 1)) = mellin stepM (-s) := by
  unfold mellin
  have hsub : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • stepM t
      = ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) • stepM t := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_diff_eq_zero
      measurableSet_Ioi.nullMeasurableSet (Set.Ioi_subset_Ioi zero_le_one) ?_
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem MeasureTheory.volume] with x hx hmem
    have hx1 : x ≠ 1 := by simpa using hx
    have hle : x ≤ 1 := not_lt.mp hmem.2
    rw [stepM_zero_of_lt_one (lt_of_le_of_ne hle hx1), smul_zero]
  rw [hsub]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, mul_comm, show -s - 1 = -(s + 1) by ring]

theorem stepM_locallyIntegrableOn : MeasureTheory.LocallyIntegrableOn stepM (Set.Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc muC (m := 1) (le_refl (0 : ℝ))
    (g := fun _ => (1 : ℂ)) ((MeasureTheory.locallyIntegrable_const 1).locallyIntegrableOn _)
  simp only [one_mul] at h
  exact h.mono_set Set.Ioi_subset_Ici_self

/-- The continuation of the self-relation-free orientation's L-series. -/
noncomputable def H (s : ℂ) : ℂ := s * mellin stepM (-s)

theorem H_differentiableAt {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) {s : ℂ} (hs : σ < s.re) :
    DifferentiableAt ℂ H s := by
  have hbot : stepM =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have : stepM =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact stepM_zero_of_lt_one ht.2
    exact this.trans_isBigO (isBigO_zero _ _)
  have hm : DifferentiableAt ℂ (mellin stepM) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -σ) (b := -s.re - 1) stepM_locallyIntegrableOn
      (by simpa using stepM_isBigO h hσ0) (by simp; linarith) hbot (by simp)
  show DifferentiableAt ℂ (fun z => z * mellin stepM (-z)) s
  exact differentiableAt_id.mul (hm.comp (f := fun z : ℂ => -z) s differentiableAt_id.neg)

theorem H_eq_LSeries {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {s : ℂ}
    (hs : 1 < s.re) : H s = LSeries muC s := by
  rw [LSeries_eq_mul_integral muC hσ0 (by linarith) (muC_LSeriesSummable hs) (partialM_isBigO h hσ0)]
  show s * mellin stepM (-s) = s * ∫ t in Set.Ioi (1 : ℝ), stepM t * (t : ℂ) ^ (-(s + 1))
  rw [integral_eq_mellinM]

/-! ## §2 — the inverse stays the inverse: `H(s) ζ(s) = 1` wherever `Re s > σ`, `s ≠ 1` -/

theorem H_mul_zeta_on_sink_side {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {s : ℂ}
    (hs : 1 < s.re) : H s * riemannZeta s = 1 := by
  rw [H_eq_LSeries h hσ0 hσ1 hs, ← LSeries_zeta_eq_riemannZeta hs, mul_comm]
  exact LSeries_zeta_mul_Lseries_moebius hs

/-- On a convex open region of `Re s > σ` avoiding `1` and reaching `Re s > 1`, the identity holds. -/
theorem H_mul_zeta_eqOn {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {W : Set ℂ}
    (hWo : IsOpen W) (hWc : Convex ℝ W) (hWσ : ∀ s ∈ W, σ < s.re) (hW1 : ∀ s ∈ W, s ≠ 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hz₀1 : 1 < z₀.re) :
    Set.EqOn (fun s => H s * riemannZeta s) (fun _ => 1) W := by
  have hΦ : AnalyticOnNhd ℂ (fun s => H s * riemannZeta s) W :=
    DifferentiableOn.analyticOnNhd (fun s hs =>
      ((H_differentiableAt h hσ0 (hWσ s hs)).mul
        (differentiableAt_riemannZeta (hW1 s hs))).differentiableWithinAt) hWo
  have hΨ : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) W := analyticOnNhd_const
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, H z * riemannZeta z = 1 := by
    have hev : ∀ᶠ z in 𝓝 z₀, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀1
    exact ((hev.filter_mono nhdsWithin_le_nhds).mono fun z hz =>
      H_mul_zeta_on_sink_side h hσ0 hσ1 hz).frequently
  exact hΦ.eqOn_of_preconnected_of_frequently_eq hΨ hWc.isPreconnected hz₀ hfreq

theorem H_mul_zeta_eq_one {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {ρ : ℂ}
    (hρ : σ < ρ.re) (hρ1 : ρ ≠ 1) : H ρ * riemannZeta ρ = 1 := by
  -- the two convex regions above and below the real axis
  have key : ∀ (W : Set ℂ), IsOpen W → Convex ℝ W → (∀ s ∈ W, σ < s.re) → (∀ s ∈ W, s ≠ 1) →
      (∃ z₀ ∈ W, 1 < z₀.re) → ρ ∈ closure W → H ρ * riemannZeta ρ = 1 := by
    intro W hWo hWc hWσ hW1 ⟨z₀, hz₀, hz₀1⟩ hcl
    have hEq := H_mul_zeta_eqOn h hσ0 hσ1 hWo hWc hWσ hW1 hz₀ hz₀1
    haveI : (𝓝[W] ρ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hc : ContinuousAt (fun s => H s * riemannZeta s) ρ :=
      (H_differentiableAt h hσ0 hρ).continuousAt.mul (differentiableAt_riemannZeta hρ1).continuousAt
    have h1 : Tendsto (fun s => H s * riemannZeta s) (𝓝[W] ρ) (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hEq hs).symm)
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h1
  have hσρ : ∀ s : ℂ, ρ.re ≤ s.re → σ < s.re := fun s hs => lt_of_lt_of_le hρ hs
  rcases le_or_gt 0 ρ.im with him | him
  · -- above (or on) the real axis
    refine key ({s | σ < s.re} ∩ {s | 0 < s.im})
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _))
      (fun s hs => hs.1) (fun s hs h1 => by rw [h1] at hs; simp at hs)
      ⟨2 + I, ⟨by simp; linarith, by simp⟩, by norm_num⟩ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨ρ + ((ε / 2 : ℝ) : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
    · show σ < _; simpa using hρ
    · show (0 : ℝ) < _; simp; linarith
    · rw [dist_eq_norm]; simp [abs_of_pos hε]; linarith
  · -- below the real axis
    refine key ({s | σ < s.re} ∩ {s | s.im < 0})
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _))
      (fun s hs => hs.1) (fun s hs h1 => by rw [h1] at hs; simp at hs)
      ⟨2 - I, ⟨by simp; linarith, by simp⟩, by norm_num⟩ (subset_closure ⟨hρ, him⟩)

/-- **F — no zero of `ζ` beyond the free balance's depth.** -/
theorem zeta_ne_zero_of_bound {σ : ℝ} (h : BoundedAtDepth M σ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {ρ : ℂ}
    (hρ : σ < ρ.re) (hρ1 : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  intro h0
  have := H_mul_zeta_eq_one h hσ0 hσ1 hρ hρ1
  rw [h0, mul_zero] at this
  exact zero_ne_one this

theorem zeta_ne_zero_of_freeBalance (h : FreeBalanceAtTheWeld) {ρ : ℂ} (hρ : 1 / 2 < ρ.re)
    (hρ1 : ρ ≠ 1) : riemannZeta ρ ≠ 0 := by
  rcases le_or_gt 1 ρ.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hε : 0 < (ρ.re - 1 / 2) / 2 := by linarith
  exact zeta_ne_zero_of_bound (h _ hε) (by linarith) (by linarith) (by linarith) hρ1

/-! ## §3 — the exchange carries every off-weld zero across the weld -/

/-- **F — THE FREE BALANCE AT THE WELD IS THE RIEMANN HYPOTHESIS.** If the self-relation-free balance is
`O(N^{½+ε})` for every `ε > 0`, Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_freeBalanceAtTheWeld (h : FreeBalanceAtTheWeld) : RiemannHypothesis := by
  intro s hs0 htriv hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    by_cases hsz : s = 0
    · rw [hsz, riemannZeta_zero] at hs0; norm_num at hs0
    set s' := 1 - s with hs'def
    have hs're : 1 / 2 < s'.re := by rw [hs'def]; simp; linarith
    have hs'1 : s' ≠ 1 := by
      intro h1; apply hsz; rw [hs'def] at h1; linear_combination -h1
    have hs'n : ∀ n : ℕ, s' ≠ -n := by
      intro n hn
      have : s'.re = -(n : ℝ) := by rw [hn]; simp
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hFE := riemannZeta_one_sub hs'n hs'1
    have h1s : 1 - s' = s := by rw [hs'def]; ring
    rw [h1s, hs0] at hFE
    have hz' := zeta_ne_zero_of_freeBalance h hs're hs'1
    have hΓ := Complex.Gamma_ne_zero hs'n
    have hpow : (2 * (Real.pi : ℂ)) ^ (-s') ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      push Not
      intro h2
      exfalso
      have : (2 * (Real.pi : ℂ)) ≠ 0 := by
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        exact mul_ne_zero two_ne_zero this
      exact this h2
    have hcos : Complex.cos ((Real.pi : ℂ) * s' / 2) = 0 := by
      have := hFE.symm
      simp only [mul_eq_zero, two_ne_zero, hpow, hΓ, hz', or_false, false_or] at this
      exact this
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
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
        push_cast at this
        exact this
      rw [hsk, hc]; ring
  · exact heq
  · exact absurd hs0 (zeta_ne_zero_of_freeBalance h hgt hs1)

/-- **F — step 3's hypothesis carries to Mathlib's `RiemannHypothesis`.** The drift of the orientation's
running balance returning into the ambient is the self-relation-free balance at the weld
(`TheDriftIsNoLowerThanTheWeld`), which gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_the_drift_returning_into_the_ambient (t : ℝ)
    (h : TheTotalsZeroIsTheClosure.ReturnsIntoTheAmbient (driftContent t)) : RiemannHypothesis :=
  riemannHypothesis_of_freeBalanceAtTheWeld
    ((RET.Convergence.TheDriftIsNoLowerThanTheWeld.the_drift_returns_into_the_ambient_iff_the_free_balance_is_at_the_weld
      t).mp h)

#print axioms H_mul_zeta_eq_one
#print axioms zeta_ne_zero_of_freeBalance
#print axioms riemannHypothesis_of_freeBalanceAtTheWeld
#print axioms riemannHypothesis_of_the_drift_returning_into_the_ambient

/-! ## §4 — the composition with the whole destroys nothing (derived, not assumed) -/

/-- **F — THE WHOLE DESTROYS NOTHING.** Composing with the whole (`g ↦ g ∗ ζ`) returns into the ambient:
an undifferentiated carrier suffices to recover what was composed, because the self-relation-free
orientation undoes it — `μ ∗ ζ = 1`, the bedrock. -/
theorem the_whole_destroys_nothing :
    ∃ E : RET.Neuro.PlasticRegisterIsForced.Sink
        (fun g : ArithmeticFunction ℤ => g * (ζ : ArithmeticFunction ℤ)),
      Subsingleton E.Carrier :=
  ⟨⟨PUnit, fun _ => PUnit.unit, fun b _ => b * μ, fun g => by
      show g * (ζ : ArithmeticFunction ℤ) * μ = g
      rw [mul_assoc, mul_comm (ζ : ArithmeticFunction ℤ) μ, moebius_mul_coe_zeta, mul_one]⟩,
    inferInstance⟩

#print axioms the_whole_destroys_nothing

/-! ## §5 — the map carrying the whole's non-destruction to a content's return -/

open RET.Convergence.TheTotalsZeroIsTheClosure (Pres here partner returnAt ReturnsIntoTheAmbient
  returning_into_the_ambient_iff_the_weld)

/-- **F — THE MAP CARRIES THE WHOLE'S NON-DESTRUCTION.** If a content's presentations are realized
faithfully as sequences (`i` injective), and its return is read (`j`) as the composition of that
realization with the whole, then the content's return destroys nothing: it is recovered through `μ`, the
whole's inverse, with the ambient as the only sink. -/
theorem the_map_carries_the_wholes_non_destruction {s : ℂ}
    (i : Pres s → ArithmeticFunction ℤ) (j : ℂ → ArithmeticFunction ℤ)
    (hi : Function.Injective i) (hc : ∀ z, j (returnAt s z) = i z * (ζ : ArithmeticFunction ℤ)) :
    ReturnsIntoTheAmbient s := by
  haveI : Nonempty (Pres s) := ⟨here s⟩
  refine ⟨fun v _ => Function.invFun i (j v * μ), fun z => ?_⟩
  show Function.invFun i (j (returnAt s z) * μ) = z
  rw [hc, mul_assoc, mul_comm (ζ : ArithmeticFunction ℤ) μ, moebius_mul_coe_zeta, mul_one]
  exact Function.leftInverse_invFun hi z

/-- **F — what such a map is.** A faithful realization of a content's presentations whose return is the
composition with the whole exists exactly when the content is on the weld. -/
theorem a_map_exists_iff_the_weld (s : ℂ) :
    (∃ (i : Pres s → ArithmeticFunction ℤ) (j : ℂ → ArithmeticFunction ℤ),
      Function.Injective i ∧ ∀ z, j (returnAt s z) = i z * (ζ : ArithmeticFunction ℤ)) ↔
      s.re = 1 / 2 := by
  constructor
  · rintro ⟨i, j, hi, hc⟩
    exact (returning_into_the_ambient_iff_the_weld s).mp (the_map_carries_the_wholes_non_destruction i j hi hc)
  · intro h
    have hz : RHConverterFixedPointAssembly.zUnifier s = s :=
      (RHConverterFixedPointAssembly.zUnifier_fixed_locus s).mpr h
    have hsub : ∀ a b : Pres s, a = b := fun a b => by
      apply Subtype.ext
      rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> rw [ha, hb] <;> simp [hz]
    exact ⟨fun _ => 0, fun _ => 0, fun a b _ => hsub a b, fun z => by simp⟩

/-- **F — with such a map at the drift, the chain closes at Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_a_map_at_the_drift (t : ℝ)
    (i : Pres (driftContent t) → ArithmeticFunction ℤ) (j : ℂ → ArithmeticFunction ℤ)
    (hi : Function.Injective i)
    (hc : ∀ z, j (returnAt (driftContent t) z) = i z * (ζ : ArithmeticFunction ℤ)) :
    RiemannHypothesis :=
  riemannHypothesis_of_the_drift_returning_into_the_ambient t
    (the_map_carries_the_wholes_non_destruction i j hi hc)

#print axioms the_map_carries_the_wholes_non_destruction
#print axioms a_map_exists_iff_the_weld
#print axioms riemannHypothesis_of_a_map_at_the_drift

end RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis
