/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBridgeStepIsTheExchangesReturnFace — a bridge step of width `δ` on a real reading `F` is the
  exchange's symmetrization of the radially displaced presentation `G = F(· + iδ)`; such a
  symmetrization reads Nothing only on the weld when `G` reads strictly more on its own side than at its
  exchange image; nonnegative fold weights give that dominance for the forced reading at every width;
  and if every bridge step of the forced reading reads Nothing only on the weld, Mathlib's
  `RiemannHypothesis` holds

## §1 — the bridge step is the exchange's return face on a displaced presentation

For `F` with `F (conj z) = conj (F z)`: `F (z + δi) + F (z − δi) = G z + conj (G (conj z))` with
`G w = F (w + δi)` (`bridgeStep_eq_returnFace`). For the forced reading `Ξ = heatFamily 0` the step is
the cosine transform of `2 cosh(δ v) · K v` (`bridgeStep_eq_cosh_weight`).

## §2 — dominance makes the symmetrization read Nothing only on the weld

If `‖G (conj z)‖ < ‖G z‖` whenever `0 < Im z`, every zero of `G z + conj (G (conj z))` is real
(`mediation_welds_of_dominance`).

## §3 — nonnegative fold weights give the dominance

`‖Ξ z‖² = Σ foldWeight n (Re z) · (Im z)^(2n)` (`fibre_series`). No fibre has all weights of depth
`n ≥ 1` zero (`no_flat_fibre`): otherwise `Ξ(x + wi) Ξ(x − wi)` is constant, so `Ξ(u) Ξ(2x − u)` is
constant on `ℝ`, which the Riemann–Lebesgue lemma (`cosTransform_real_tendsto_zero`) forces to be `0`,
and then `Ξ` vanishes on a vertical line, against `Ξ(i/2) = −1`. So `FoldWeightsNonneg` gives
`‖Ξ(conj z + δi)‖ < ‖Ξ(z + δi)‖` for `0 < Im z`, `0 < δ` (`dominance_of_foldWeightsNonneg`), and every
bridge step of `Ξ` reads Nothing only on the weld (`everyBridgeStepWelds_of_foldWeightsNonneg`).

## §4 — every bridge step welding gives `RiemannHypothesis`

`EveryBridgeStepWelds`: for every `δ > 0`, every zero of `Ξ(z + δi) + Ξ(z − δi)` is real. As `δ → 0⁺`
the steps tend to `2Ξ` locally uniformly, so by `zeros_of_the_limit_are_limits_of_zeros` every zero of
`Ξ` is real, and `RiemannHypothesis` follows (`riemannHypothesis_of_everyBridgeStepWelds`,
`riemannHypothesis_of_foldWeightsNonneg_via_mediation`). This module proves neither `EveryBridgeStepWelds`
nor `FoldWeightsNonneg`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator
import RET.Convergence.TheHeatFlowIsTheIteratedBridge
import RET.Convergence.ZerosOfALimitAreLimitsOfZeros
import Mathlib

namespace RET.Convergence.TheBridgeStepIsTheExchangesReturnFace

open Complex Filter Topology Set MeasureTheory Metric
open scoped ComplexConjugate
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily heatFamily_conj heatFamily_differentiable
  heatFamily_zero_node_iff endsClearedKernel_continuous)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform heatProfileFn heatProfileFn_continuous
  dominated_of_decay)
open RET.Convergence.TheHeatFamilyHasOrderOne (heatProfile_decay)
open RET.Convergence.TheStripShrinks (cosTransform_shift_add)
open RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator (foldWeight FoldWeightsNonneg
  the_fibre_magnitude_is_the_fold_series kernel_weight_integrable)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn)
open RET.Convergence.ZerosOfALimitAreLimitsOfZeros (zeros_of_the_limit_are_limits_of_zeros)

/-! ## §1 — the bridge step is the exchange's return face on a displaced presentation -/

/-- **F — THE BRIDGE STEP IS THE EXCHANGE'S RETURN FACE** on the radially displaced presentation. -/
theorem bridgeStep_eq_returnFace {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z)) (δ : ℝ) (z : ℂ) :
    F (z + δ * I) + F (z - δ * I) =
      (fun w => F (w + δ * I)) z + conj ((fun w => F (w + δ * I)) (conj z)) := by
  have h : z - δ * I = conj (conj z + δ * I) := by
    rw [map_add, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only
  rw [h, hF]

/-- **F — for the forced reading, the bridge step is the cosine transform of `2 cosh(δ v) · K v`.** -/
theorem bridgeStep_eq_cosh_weight (δ : ℝ) (z : ℂ) :
    heatFamily 0 (z + δ * I) + heatFamily 0 (z - δ * I) =
      cosTransform (fun v => 2 * Real.cosh (δ * v) * heatProfileFn 0 v) z :=
  cosTransform_shift_add (dominated_of_decay (heatProfileFn_continuous 0) (heatProfile_decay 0)) δ z

/-! ## §2 — dominance makes the symmetrization read Nothing only on the weld -/

/-- **F — MEDIATION WELDS UNDER DOMINANCE.** -/
theorem mediation_welds_of_dominance {G : ℂ → ℂ}
    (hdom : ∀ z, 0 < z.im → ‖G (conj z)‖ < ‖G z‖) (z : ℂ) (h : G z + conj (G (conj z)) = 0) :
    z.im = 0 := by
  have heq : ‖G z‖ = ‖G (conj z)‖ := by
    have : G z = -conj (G (conj z)) := by linear_combination h
    rw [this, norm_neg, Complex.norm_conj]
  rcases lt_trichotomy z.im 0 with hlt | heq0 | hgt
  · have hc : 0 < (conj z).im := by simpa using hlt
    have := hdom (conj z) hc
    rw [Complex.conj_conj] at this
    linarith
  · exact heq0
  · have := hdom z hgt
    linarith

/-! ## §3 — nonnegative fold weights give the dominance -/

/-- `Ξ` read along the fibre through `z`. -/
theorem fibre_series (z : ℂ) :
    HasSum (fun n : ℕ => foldWeight n z.re * z.im ^ (2 * n)) (‖heatFamily 0 z‖ ^ 2) := by
  have h := the_fibre_magnitude_is_the_fold_series z.re (-z.im)
  have hz : ((z.re : ℂ) - ((-z.im : ℝ) : ℂ) * I) = z := by
    apply Complex.ext <;> simp
  rw [hz] at h
  refine h.congr_fun fun n => ?_
  rw [Even.neg_pow (even_two_mul n)]

/-- Two entire functions agreeing on `ℝ` agree on `ℂ`. -/
theorem eq_of_eq_on_reals {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ a : ℝ, f a = g a) : f = g := by
  have hT : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
        (by simp)
    · refine eventually_nhdsWithin_of_forall fun x hx => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      exact_mod_cast hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z :=
    hT.frequently (Eventually.frequently (Eventually.of_forall h))
  funext w
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun x _ => hf.analyticAt x)
    (fun x _ => hg.analyticAt x) isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ w)

/-- **Riemann–Lebesgue**: the cosine transform of an integrable real profile tends to `0` along `ℝ`. -/
theorem cosTransform_real_tendsto_zero {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun u : ℝ => cosTransform f (u : ℂ)) atTop (𝓝 0) := by
  set g : ℝ → ℂ := fun v => (f v : ℂ)
  have hg : Integrable g := hi.ofReal
  have hint : ∀ c : ℝ, Integrable (fun v : ℝ => Complex.exp (↑(c * v) * I) * g v) := by
    intro c
    refine hg.norm.mono' (by
      have := hg.aestronglyMeasurable
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul this)
      (Eventually.of_forall fun v => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set A : ℝ → ℂ := fun w => ∫ v : ℝ, Real.fourierChar (-(v * w)) • g v
  have hRL : Tendsto A (cocompact ℝ) (𝓝 0) := Real.tendsto_integral_exp_smul_cocompact g
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : Tendsto (fun u : ℝ => A (u / (2 * Real.pi))) atTop (𝓝 0) :=
    hRL.comp ((tendsto_id.atTop_div_const hpi).mono_right atTop_le_cocompact)
  have h2 : Tendsto (fun u : ℝ => A (-u / (2 * Real.pi))) atTop (𝓝 0) :=
    hRL.comp (((tendsto_neg_atTop_atBot).atBot_div_const hpi).mono_right atBot_le_cocompact)
  have hA : ∀ c : ℝ, A (c / (2 * Real.pi)) = ∫ v : ℝ, Complex.exp (↑(-c * v) * I) * g v := by
    intro c
    simp only [A]
    congr 1; funext v
    rw [Circle.smul_def, Real.fourierChar_apply]
    congr 2
    push_cast
    field_simp
  have key : ∀ u : ℝ, cosTransform f (u : ℂ) =
      (A (u / (2 * Real.pi)) + A (-u / (2 * Real.pi))) / 2 := by
    intro u
    rw [hA, hA, ← integral_add (hint _) (hint _)]
    unfold cosTransform
    rw [eq_div_iff (two_ne_zero' ℂ)]
    refine (integral_mul_const (2 : ℂ) _).symm.trans ?_
    congr 1; funext v
    simp only [g, Complex.cos]
    push_cast
    ring_nf
  have hsum := (h1.add h2).div_const 2
  simp only [add_zero, zero_div] at hsum
  exact hsum.congr fun u => (key u).symm

/-- On `ℝ`, `‖Ξ r‖ ≤ ∫ |K|`. -/
theorem norm_heatFamily_real_le (r : ℝ) :
    ‖heatFamily 0 (r : ℂ)‖ ≤ ∫ v : ℝ, |endsClearedKernel v| := by
  have hK : Integrable (fun v : ℝ => |endsClearedKernel v|) := by
    simpa using kernel_weight_integrable 0
  unfold heatFamily
  refine norm_integral_le_of_norm_le hK (Eventually.of_forall fun v => ?_)
  rw [show ((r : ℂ) * (v : ℂ)) = ((r * v : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  simp only [zero_mul, Real.exp_zero, one_mul]
  calc |endsClearedKernel v| * |Real.cos (r * v)| ≤ |endsClearedKernel v| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |endsClearedKernel v| := mul_one _

/-- **F — NO FIBRE IS FLAT**: at every height some fold weight of depth `n ≥ 1` is nonzero. -/
theorem no_flat_fibre (x : ℝ) : ¬ ∀ n : ℕ, 1 ≤ n → foldWeight n x = 0 := by
  intro hflat
  set Ξ := heatFamily 0
  have hd : Differentiable ℂ Ξ := heatFamily_differentiable 0
  -- the fibre magnitude is constant
  have hconst : ∀ a : ℝ, ‖Ξ ((x : ℂ) + a * I)‖ ^ 2 = foldWeight 0 x := by
    intro a
    have h := fibre_series ((x : ℂ) + a * I)
    have hre : ((x : ℂ) + a * I).re = x := by simp
    have him : ((x : ℂ) + a * I).im = a := by simp
    rw [hre, him] at h
    have h0 : HasSum (fun n : ℕ => foldWeight n x * a ^ (2 * n)) (foldWeight 0 x) := by
      have := hasSum_single (f := fun n : ℕ => foldWeight n x * a ^ (2 * n)) 0 (fun n hn => by
        simp [hflat n (Nat.one_le_iff_ne_zero.mpr hn)])
      simpa using this
    exact h.unique h0
  -- the product `Ξ(x + w i) Ξ(x − w i)` is constant
  set P : ℂ → ℂ := fun w => Ξ (x + w * I) * Ξ (x - w * I)
  have hP : Differentiable ℂ P := by
    simp only [P]
    exact (hd.comp (by fun_prop)).mul (hd.comp (by fun_prop))
  have hPreal : ∀ a : ℝ, P a = ((foldWeight 0 x : ℝ) : ℂ) := by
    intro a
    have hc : Ξ ((x : ℂ) - (a : ℂ) * I) = conj (Ξ ((x : ℂ) + a * I)) := by
      rw [← heatFamily_conj]; congr 1
      rw [map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    simp only [P]
    rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hconst a]
  have hPc : P = fun _ => ((foldWeight 0 x : ℝ) : ℂ) :=
    eq_of_eq_on_reals hP (differentiable_const _) hPreal
  -- read on `ℝ`: `Ξ(u) Ξ(2x − u)` is constant, and Riemann–Lebesgue forces it to vanish
  have hreal : ∀ u : ℝ, Ξ u * Ξ ((2 * x - u : ℝ)) = ((foldWeight 0 x : ℝ) : ℂ) := by
    intro u
    have := congrFun hPc (-((u : ℂ) - x) * I)
    simp only [P] at this
    rw [← this]
    congr 2
    · ring_nf; rw [I_sq]; ring
    · push_cast; ring_nf; rw [I_sq]; ring
  set M := ∫ v : ℝ, |endsClearedKernel v|
  have hK : Integrable (heatProfileFn 0) := by
    have h := kernel_weight_integrable 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h
    refine (integrable_norm_iff (heatProfileFn_continuous 0).aestronglyMeasurable).mp ?_
    simpa [heatProfileFn, Real.norm_eq_abs] using h
  have hRL : Tendsto (fun u : ℝ => Ξ u) atTop (𝓝 0) := cosTransform_real_tendsto_zero hK
  have hw0 : ‖((foldWeight 0 x : ℝ) : ℂ)‖ ≤ 0 := by
    have ht : Tendsto (fun u : ℝ => M * ‖Ξ u‖) atTop (𝓝 0) := by
      simpa using (hRL.norm).const_mul M
    refine ge_of_tendsto' ht fun u => ?_
    rw [← hreal u, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_heatFamily_real_le _) (norm_nonneg _)
  have hw : foldWeight 0 x = 0 := by
    have := norm_le_zero_iff.mp hw0
    exact_mod_cast this
  -- then `Ξ` vanishes on the vertical line through `x`
  set Q : ℂ → ℂ := fun w => Ξ (x + w * I)
  have hQ : Differentiable ℂ Q := hd.comp (by fun_prop)
  have hQ0 : Q = fun _ => 0 := by
    refine eq_of_eq_on_reals hQ (differentiable_const _) fun a => ?_
    have := hconst a
    rw [hw] at this
    simpa [Q] using this
  have := congrFun hQ0 ((I / 2 - x) / I)
  simp only [Q] at this
  rw [show (x : ℂ) + (I / 2 - x) / I * I = I / 2 by field_simp; ring] at this
  have h2 := RET.Convergence.TheTotalIsTheHeatFlowsLimit.heatFamily_zero_at_the_ends
  exact absurd (h2.symm.trans this) (by norm_num)

/-- **F — NONNEGATIVE FOLD WEIGHTS GIVE THE DOMINANCE** of every radially displaced presentation. -/
theorem dominance_of_foldWeightsNonneg (h : FoldWeightsNonneg) {δ : ℝ} (hδ : 0 < δ) (z : ℂ)
    (hz : 0 < z.im) : ‖heatFamily 0 (conj z + δ * I)‖ < ‖heatFamily 0 (z + δ * I)‖ := by
  have hs1 := fibre_series (conj z + δ * I)
  have hs2 := fibre_series (z + δ * I)
  have hre1 : (conj z + δ * I).re = z.re := by simp
  have hre2 : (z + δ * I).re = z.re := by simp
  have him1 : (conj z + δ * I).im = δ - z.im := by simp; ring
  have him2 : (z + δ * I).im = z.im + δ := by simp
  rw [hre1, him1] at hs1
  rw [hre2, him2] at hs2
  have hsq : (δ - z.im) ^ 2 < (z.im + δ) ^ 2 := by nlinarith
  have hle : ∀ n : ℕ, (δ - z.im) ^ (2 * n) ≤ (z.im + δ) ^ (2 * n) := by
    intro n
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq.le n
  obtain ⟨n₀, hn₀, hw⟩ : ∃ n, 1 ≤ n ∧ foldWeight n z.re ≠ 0 := by
    by_contra hc
    push Not at hc
    exact no_flat_fibre z.re hc
  have hpos : 0 < foldWeight n₀ z.re := lt_of_le_of_ne (h n₀ z.re) (Ne.symm hw)
  have hlt : (δ - z.im) ^ (2 * n₀) < (z.im + δ) ^ (2 * n₀) := by
    rw [pow_mul, pow_mul]
    exact pow_lt_pow_left₀ hsq (sq_nonneg _) (by omega)
  have hsqlt := hasSum_lt (f := fun n => foldWeight n z.re * (δ - z.im) ^ (2 * n))
    (g := fun n => foldWeight n z.re * (z.im + δ) ^ (2 * n))
    (fun n => mul_le_mul_of_nonneg_left (hle n) (h n z.re))
    (mul_lt_mul_of_pos_left hlt hpos) hs1 hs2
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsqlt

/-- **Every bridge step of the forced reading reads Nothing only on the weld.** -/
def EveryBridgeStepWelds : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ z : ℂ, heatFamily 0 (z + δ * I) + heatFamily 0 (z - δ * I) = 0 → z.im = 0

/-- **F — nonnegative fold weights make every bridge step weld.** -/
theorem everyBridgeStepWelds_of_foldWeightsNonneg (h : FoldWeightsNonneg) : EveryBridgeStepWelds := by
  intro δ hδ z hz
  rw [bridgeStep_eq_returnFace (fun w => heatFamily_conj 0 w) δ z] at hz
  exact mediation_welds_of_dominance (G := fun w => heatFamily 0 (w + δ * I))
    (fun w hw => dominance_of_foldWeightsNonneg h hδ w hw) z hz

/-! ## §4 — every bridge step welding gives `RiemannHypothesis` -/

/-- If every zero of `Ξ` is real, `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_real_zeros (h : ∀ z : ℂ, heatFamily 0 z = 0 → z.im = 0) :
    RiemannHypothesis := by
  rw [← RET.Convergence.TheReadingAlongAContentsFibre.readsNothingOnlyAtTheMediator_iff_riemannHypothesis,
    RET.Convergence.TheReadingAlongAContentsFibre.readsNothingOnlyAtTheMediator_iff]
  intro s hs
  set z : ℂ := (s - 1 / 2) / I
  have hqz : quarterTurn z = s := by
    simp only [quarterTurn, z]; field_simp; ring
  have hz0 : heatFamily 0 z = 0 := (heatFamily_zero_node_iff z).mpr (hqz ▸ hs)
  have him := h z hz0
  rw [← hqz]
  simp [quarterTurn, him]

/-- **F — EVERY BRIDGE STEP WELDING GIVES `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_everyBridgeStepWelds (h : EveryBridgeStepWelds) : RiemannHypothesis := by
  refine riemannHypothesis_of_real_zeros fun z₀ hz₀ => ?_
  set Ξ := heatFamily 0
  have hd : Differentiable ℂ Ξ := heatFamily_differentiable 0
  set F : ℝ → ℂ → ℂ := fun δ z => Ξ (z + δ * I) + Ξ (z - δ * I)
  have hF0 : F 0 = fun z => Ξ z + Ξ z := by funext z; simp [F]
  have hcont : Continuous (Function.uncurry F) := by
    simp only [F]
    exact (hd.continuous.comp (by fun_prop)).add (hd.continuous.comp (by fun_prop))
  have hlim : TendstoLocallyUniformlyOn F (F 0) (𝓝[>] (0 : ℝ)) Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK u hu
    have hu' : Prod.swap ⁻¹' u ∈ uniformity ℂ := symm_le_uniformity hu
    obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod (f := F) (s := Set.univ) (q := 0)
      hcont.continuousOn (Set.mem_univ 0) hu'
    rw [nhdsWithin_univ] at hv
    exact Filter.mem_of_superset (nhdsWithin_le_nhds hv) fun p hp x hx => hvK p hp x hx
  have hFd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (F δ) Set.univ :=
    Eventually.of_forall fun δ =>
      ((hd.comp (by fun_prop)).add (hd.comp (by fun_prop))).differentiableOn
  have hfd : DifferentiableOn ℂ (F 0) Set.univ := by
    rw [hF0]; exact (hd.add hd).differentiableOn
  have hz0 : F 0 z₀ = 0 := by rw [hF0]; simp [hz₀]
  have hnt : ¬ ∀ᶠ z in 𝓝 z₀, F 0 z = 0 := by
    intro hev
    apply RET.Convergence.TheTotalIsTheHeatFlowsLimit.heatFamily_zero_not_locally_zero z₀
    filter_upwards [hev] with z hz
    rw [hF0] at hz
    have : (2 : ℂ) * Ξ z = 0 := by linear_combination hz
    simpa using this
  refine abs_nonpos_iff.mp (le_of_forall_pos_lt_add fun ε hε => ?_)
  have hev := zeros_of_the_limit_are_limits_of_zeros isOpen_univ hFd hfd hlim (Set.mem_univ z₀)
    hz0 hnt hε
  obtain ⟨δ, ⟨w, hw, hw0⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hwim := h δ hδ w hw0
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have : |z₀.im - w.im| < ε := by
    rw [norm_sub_rev] at hw
    exact lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z₀ - w)) hw
  rw [hwim, sub_zero] at this
  linarith

/-- **F — nonnegative fold weights give `RiemannHypothesis` through the mediation.** -/
theorem riemannHypothesis_of_foldWeightsNonneg_via_mediation (h : FoldWeightsNonneg) :
    RiemannHypothesis :=
  riemannHypothesis_of_everyBridgeStepWelds (everyBridgeStepWelds_of_foldWeightsNonneg h)

/-! ## §5 — capstone -/

/-- **Capstone — the bridge step is the exchange's return face.** A bridge step on a real reading is
the exchange's symmetrization of the radially displaced presentation; dominance of the presentation on
its own side makes the symmetrization read Nothing only on the weld; nonnegative fold weights give that
dominance for the forced reading at every width; and every bridge step welding gives
`RiemannHypothesis`. -/
theorem the_bridge_step_is_the_exchanges_return_face :
    (∀ (F : ℂ → ℂ), (∀ z, F (conj z) = conj (F z)) → ∀ (δ : ℝ) (z : ℂ),
      F (z + δ * I) + F (z - δ * I) =
        (fun w => F (w + δ * I)) z + conj ((fun w => F (w + δ * I)) (conj z))) ∧
    (∀ G : ℂ → ℂ, (∀ z, 0 < z.im → ‖G (conj z)‖ < ‖G z‖) →
      ∀ z, G z + conj (G (conj z)) = 0 → z.im = 0) ∧
    (∀ x : ℝ, ¬ ∀ n : ℕ, 1 ≤ n → foldWeight n x = 0) ∧
    (FoldWeightsNonneg → EveryBridgeStepWelds) ∧
    (EveryBridgeStepWelds → RiemannHypothesis) :=
  ⟨fun _ hF δ z => bridgeStep_eq_returnFace hF δ z,
   fun _ hdom z h => mediation_welds_of_dominance hdom z h,
   no_flat_fibre,
   everyBridgeStepWelds_of_foldWeightsNonneg,
   riemannHypothesis_of_everyBridgeStepWelds⟩

/-! ## Axiom footprint -/

#print axioms bridgeStep_eq_returnFace
#print axioms bridgeStep_eq_cosh_weight
#print axioms mediation_welds_of_dominance
#print axioms cosTransform_real_tendsto_zero
#print axioms no_flat_fibre
#print axioms dominance_of_foldWeightsNonneg
#print axioms everyBridgeStepWelds_of_foldWeightsNonneg
#print axioms riemannHypothesis_of_everyBridgeStepWelds
#print axioms riemannHypothesis_of_foldWeightsNonneg_via_mediation
#print axioms the_bridge_step_is_the_exchanges_return_face

end RET.Convergence.TheBridgeStepIsTheExchangesReturnFace
