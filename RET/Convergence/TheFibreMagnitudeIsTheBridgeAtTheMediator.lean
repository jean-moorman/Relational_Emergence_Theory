/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheFibreMagnitudeIsTheBridgeAtTheMediator — along the fibre at height `t`, the forced reading's
  magnitude is the bridge acting on the kernel's pairs, read at the mediator; it is a series in the
  folded radial displacement `δ²` whose weights are read at the mediator; the depth-`0` weight is the
  mediator's own magnitude; and nonnegative weights put every node at the mediator

## §1 — the bridge on the pairs

With `K = endsClearedKernel` and `Ξ = heatFamily 0`, for real `t, δ`:

  > `‖Ξ(t − δi)‖² = ∫ u, ∫ v, K u · K v · cos(t(u − v)) · cosh(δ(u + v))`
  > (`the_fibre_magnitude_is_the_bridge`).

Each pair `(u, v)` enters through `cosh(δ(u + v))`, the bridge step at offset `u + v`, and through
`cos(t(u − v))`, its reading at height `t`.

## §2 — the fold-depth weights

`foldWeight n t := ∫ u, ∫ v, K u · K v · cos(t(u − v)) · (u + v)^(2n) / (2n)!`. Then

  > `HasSum (fun n => foldWeight n t * δ^(2n)) ‖Ξ(t − δi)‖²` (`the_fibre_magnitude_is_the_fold_series`):

only even powers of `δ` occur, and every weight is read at the mediator `δ = 0`. The depth-`0` weight is
the mediator's own magnitude, `foldWeight 0 t = ‖Ξ t‖²` (`foldWeight_zero`).

## §3 — nonnegative weights put every node at the mediator

`FoldWeightsNonneg : ∀ n t, 0 ≤ foldWeight n t`. It implies `ReadsNothingOnlyAtTheMediator`
(`readsNothingOnlyAtTheMediator_of_foldWeightsNonneg`) and Mathlib's `RiemannHypothesis`
(`riemannHypothesis_of_foldWeightsNonneg`). This module does not prove `FoldWeightsNonneg`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheReadingAlongAContentsFibre
import RET.Convergence.TheTotalIsTheHeatFlowsLimit
import Mathlib

namespace RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator

open Complex MeasureTheory
open Filter Topology
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel endsClearedKernel_even)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily)

/-- The bridge's reading of the pair `(u, v)` at height `t` and radial offset `δ`. -/
noncomputable def pairBridge (t δ u v : ℝ) : ℝ :=
  endsClearedKernel u * endsClearedKernel v * Real.cos (t * (u - v)) * Real.cosh (δ * (u + v))

/-- The fold-depth weight at depth `n` and height `t`, read at the mediator. -/
noncomputable def foldWeight (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ, endsClearedKernel u * endsClearedKernel v * Real.cos (t * (u - v)) *
    ((u + v) ^ (2 * n) / ((2 * n).factorial : ℝ))

/-! ## Analytic preliminaries -/

/-- `cosh x ≤ e^{|x|}`. -/
theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.exp_le_exp.mpr (show -|x| ≤ |x| by linarith [abs_nonneg x])
  linarith

/-- `|sinh x| ≤ e^{|x|}`. -/
theorem abs_sinh_le_exp_abs (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  rw [Real.abs_sinh]
  exact (Real.sinh_lt_cosh |x|).le.trans ((cosh_le_exp_abs |x|).trans_eq (by rw [abs_abs]))

/-- Every exponential weight of the kernel is integrable. -/
theorem kernel_weight_integrable (α : ℝ) :
    Integrable (fun v => Real.exp (α * |v|) * |endsClearedKernel v|) := by
  have h := RET.Convergence.TheHeatFamilyOfTheTotal.weighted_kernel_integrable 0 α
  simpa using h

/-- A continuous profile bounded by an exponential weight of the kernel is integrable. -/
theorem integrable_of_kernel_bound {f : ℝ → ℝ} (hf : Continuous f) (α : ℝ)
    (hb : ∀ v, |f v| ≤ Real.exp (α * |v|) * |endsClearedKernel v|) : Integrable f :=
  (kernel_weight_integrable α).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hb v)

/-- The kernel times a factor bounded by `1` and a factor bounded by `e^{|δ v|}`. -/
theorem profile_bound {δ v T H : ℝ} (hT : |T| ≤ 1) (hH : |H| ≤ Real.exp |δ * v|) :
    |endsClearedKernel v * T * H| ≤ Real.exp (|δ| * |v|) * |endsClearedKernel v| := by
  rw [abs_mul δ v] at hH
  rw [abs_mul, abs_mul]
  calc |endsClearedKernel v| * |T| * |H| ≤ |endsClearedKernel v| * 1 * Real.exp (|δ| * |v|) := by
        gcongr
    _ = Real.exp (|δ| * |v|) * |endsClearedKernel v| := by ring

/-- An odd real profile integrates to `0`. -/
theorem integral_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ v, f (-v) = -f v) : ∫ v, f v = 0 := by
  have h := integral_neg_eq_self f volume
  simp_rw [hf, integral_neg] at h
  linarith

/-! ## §1 — the bridge on the pairs -/

/-- The kernel's profile `K v cos(t v) cosh(δ v)`. -/
noncomputable def pCC (t δ v : ℝ) : ℝ :=
  endsClearedKernel v * Real.cos (t * v) * Real.cosh (δ * v)

/-- The kernel's profile `K v cos(t v) sinh(δ v)`. -/
noncomputable def pCS (t δ v : ℝ) : ℝ :=
  endsClearedKernel v * Real.cos (t * v) * Real.sinh (δ * v)

/-- The kernel's profile `K v sin(t v) cosh(δ v)`. -/
noncomputable def pSC (t δ v : ℝ) : ℝ :=
  endsClearedKernel v * Real.sin (t * v) * Real.cosh (δ * v)

/-- The kernel's profile `K v sin(t v) sinh(δ v)`. -/
noncomputable def pSS (t δ v : ℝ) : ℝ :=
  endsClearedKernel v * Real.sin (t * v) * Real.sinh (δ * v)

theorem integrable_pCC (t δ : ℝ) : Integrable (pCC t δ) := by
  have := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  refine integrable_of_kernel_bound (by unfold pCC; fun_prop) |δ| fun v => ?_
  exact profile_bound (Real.abs_cos_le_one _) ((le_of_eq (abs_of_pos (Real.cosh_pos _))).trans
    (cosh_le_exp_abs _))

theorem integrable_pCS (t δ : ℝ) : Integrable (pCS t δ) := by
  have := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  refine integrable_of_kernel_bound (by unfold pCS; fun_prop) |δ| fun v => ?_
  exact profile_bound (Real.abs_cos_le_one _) (abs_sinh_le_exp_abs _)

theorem integrable_pSC (t δ : ℝ) : Integrable (pSC t δ) := by
  have := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  refine integrable_of_kernel_bound (by unfold pSC; fun_prop) |δ| fun v => ?_
  exact profile_bound (Real.abs_sin_le_one _) ((le_of_eq (abs_of_pos (Real.cosh_pos _))).trans
    (cosh_le_exp_abs _))

theorem integrable_pSS (t δ : ℝ) : Integrable (pSS t δ) := by
  have := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  refine integrable_of_kernel_bound (by unfold pSS; fun_prop) |δ| fun v => ?_
  exact profile_bound (Real.abs_sin_le_one _) (abs_sinh_le_exp_abs _)

/-- The mixed profile `K cos sinh` integrates to `0`. -/
theorem integral_pCS (t δ : ℝ) : ∫ v, pCS t δ v = 0 :=
  integral_eq_zero_of_odd fun v => by
    simp [pCS, endsClearedKernel_even, mul_neg, Real.cos_neg, Real.sinh_neg]

/-- The mixed profile `K sin cosh` integrates to `0`. -/
theorem integral_pSC (t δ : ℝ) : ∫ v, pSC t δ v = 0 :=
  integral_eq_zero_of_odd fun v => by
    simp [pSC, endsClearedKernel_even, mul_neg, Real.sin_neg, Real.cosh_neg]

/-- The bridge on a pair splits into the four products of profiles. -/
theorem pairBridge_split (t δ u v : ℝ) :
    pairBridge t δ u v = pCC t δ u * pCC t δ v + pCS t δ u * pCS t δ v +
      pSC t δ u * pSC t δ v + pSS t δ u * pSS t δ v := by
  unfold pairBridge pCC pCS pSC pSS
  rw [mul_sub, Real.cos_sub, mul_add δ u v, Real.cosh_add]
  ring

/-- The inner integral of the bridge. -/
theorem integral_pairBridge_inner (t δ u : ℝ) :
    ∫ v, pairBridge t δ u v = pCC t δ u * (∫ v, pCC t δ v) + pSS t δ u * (∫ v, pSS t δ v) := by
  have h1 := (integrable_pCC t δ).const_mul (pCC t δ u)
  have h2 := (integrable_pCS t δ).const_mul (pCS t δ u)
  have h3 := (integrable_pSC t δ).const_mul (pSC t δ u)
  have h4 := (integrable_pSS t δ).const_mul (pSS t δ u)
  have h12 : Integrable (fun v => pCC t δ u * pCC t δ v + pCS t δ u * pCS t δ v) := h1.add h2
  have h123 : Integrable (fun v => pCC t δ u * pCC t δ v + pCS t δ u * pCS t δ v +
      pSC t δ u * pSC t δ v) := h12.add h3
  simp_rw [pairBridge_split]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pCS, integral_pSC]
  ring

/-- Along the fibre, the reading is `∫ K cos cosh + i ∫ K sin sinh`. -/
theorem heatFamily_zero_on_the_fibre (t δ : ℝ) :
    heatFamily 0 ((t : ℂ) - (δ : ℂ) * I) =
      ((∫ v, pCC t δ v : ℝ) : ℂ) + ((∫ v, pSS t δ v : ℝ) : ℂ) * I := by
  unfold heatFamily
  have hpt : ∀ v : ℝ, ((Real.exp (0 * v ^ 2) * endsClearedKernel v : ℝ) : ℂ) *
      Complex.cos (((t : ℂ) - (δ : ℂ) * I) * v) = (pCC t δ v : ℂ) + (pSS t δ v : ℂ) * I := by
    intro v
    have e : ((t : ℂ) - (δ : ℂ) * I) * v = ((t * v : ℝ) : ℂ) - ((δ * v : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [pCC, pSS, zero_mul, Real.exp_zero, one_mul]
    push_cast
    ring
  simp_rw [hpt]
  have h1 : Integrable (fun v => (pCC t δ v : ℂ)) := (integrable_pCC t δ).ofReal
  have h2 : Integrable (fun v => (pSS t δ v : ℂ) * I) := (integrable_pSS t δ).ofReal.mul_const I
  have h3 : ∫ v, (pSS t δ v : ℂ) * I = (∫ v, (pSS t δ v : ℂ)) * I := integral_mul_const _ _
  rw [integral_add h1 h2, h3, integral_complex_ofReal, integral_complex_ofReal]

/-- **F — the fibre magnitude is the bridge on the pairs**: `‖Ξ(t − δi)‖² = ∫∫ pairBridge t δ`. -/
theorem the_fibre_magnitude_is_the_bridge (t δ : ℝ) :
    ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 = ∫ u : ℝ, ∫ v : ℝ, pairBridge t δ u v := by
  rw [heatFamily_zero_on_the_fibre, Complex.sq_norm, normSq_add_mul_I]
  simp_rw [integral_pairBridge_inner]
  rw [integral_add ((integrable_pCC t δ).mul_const _) ((integrable_pSS t δ).mul_const _),
    integral_mul_const, integral_mul_const]
  ring

/-! ## §2 — the fold-depth weights -/

/-- The kernel pair read at height `t`. -/
noncomputable def pairReading (t u v : ℝ) : ℝ :=
  endsClearedKernel u * endsClearedKernel v * Real.cos (t * (u - v))

/-- The pair reading against the radial weight is dominated by a product of kernel weights. -/
theorem pair_bound (t δ u v : ℝ) :
    |pairReading t u v| * Real.exp |δ * (u + v)| ≤
      (Real.exp (|δ| * |u|) * |endsClearedKernel u|) *
        (Real.exp (|δ| * |v|) * |endsClearedKernel v|) := by
  have h1 : |δ * (u + v)| ≤ |δ| * |u| + |δ| * |v| := by
    rw [abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le u v) (abs_nonneg δ)
  unfold pairReading
  rw [abs_mul, abs_mul]
  calc |endsClearedKernel u| * |endsClearedKernel v| * |Real.cos (t * (u - v))| *
        Real.exp |δ * (u + v)|
      ≤ |endsClearedKernel u| * |endsClearedKernel v| * 1 * Real.exp (|δ| * |u| + |δ| * |v|) := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = _ := by rw [Real.exp_add]; ring

/-- For fixed `u`, the pair reading against the radial weight is integrable in `v`. -/
theorem pair_inner_integrable (t δ u : ℝ) :
    Integrable (fun v => |pairReading t u v| * Real.exp |δ * (u + v)|) := by
  have := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  refine ((kernel_weight_integrable |δ|).const_mul
    (Real.exp (|δ| * |u|) * |endsClearedKernel u|)).mono'
    (Continuous.aestronglyMeasurable (by unfold pairReading; fun_prop))
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pair_bound t δ u v

/-- The cosh series passes through an integral whose `e^{|w|}`-weighted profile is integrable. -/
theorem hasSum_integral_cosh_series {g w : ℝ → ℝ} (hg : Continuous g) (hw : Continuous w)
    (hI : Integrable (fun v => |g v| * Real.exp |w v|)) :
    HasSum (fun n : ℕ => ∫ v, g v * (w v ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (∫ v, g v * Real.cosh (w v)) := by
  refine hasSum_integral_of_dominated_convergence
    (fun n v => |g v| * (|w v| ^ (2 * n) / ((2 * n).factorial : ℝ)))
    (fun n => (by fun_prop : Continuous fun v =>
      g v * (w v ^ (2 * n) / ((2 * n).factorial : ℝ))).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun v => le_of_eq ?_)
    (Eventually.of_forall fun v => ((Real.hasSum_cosh |w v|).mul_left |g v|).summable)
    ?_
    (Eventually.of_forall fun v => (Real.hasSum_cosh (w v)).mul_left (g v))
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  · have e : (fun v => ∑' n : ℕ, |g v| * (|w v| ^ (2 * n) / ((2 * n).factorial : ℝ))) =
        fun v => |g v| * Real.cosh |w v| :=
      funext fun v => ((Real.hasSum_cosh |w v|).mul_left |g v|).tsum_eq
    rw [e]
    refine hI.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact (cosh_le_exp_abs _).trans_eq (by rw [abs_abs])

/-- **F — the fibre magnitude is the fold series**: `Σₙ foldWeight n t · δ^(2n) = ‖Ξ(t − δi)‖²`. -/
theorem the_fibre_magnitude_is_the_fold_series (t δ : ℝ) :
    HasSum (fun n : ℕ => foldWeight n t * δ ^ (2 * n))
      (‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2) := by
  have hK := RET.Convergence.TheHeatFamilyOfTheTotal.endsClearedKernel_continuous
  have key : (fun n : ℕ => foldWeight n t * δ ^ (2 * n)) = fun n : ℕ =>
      ∫ u : ℝ, ∫ v : ℝ, pairReading t u v *
        ((δ * (u + v)) ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    funext n
    unfold foldWeight
    rw [← integral_mul_const]
    congr 1; funext u
    rw [← integral_mul_const]
    congr 1; funext v
    unfold pairReading
    rw [mul_pow]
    ring
  rw [key, the_fibre_magnitude_is_the_bridge]
  have habs : ∀ u : ℝ, HasSum (fun n : ℕ => ∫ v, |pairReading t u v| *
      ((δ * (u + v)) ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (∫ v, |pairReading t u v| * Real.cosh (δ * (u + v))) := fun u =>
    hasSum_integral_cosh_series (g := fun v => |pairReading t u v|) (w := fun v => δ * (u + v))
      (by unfold pairReading; fun_prop) (by fun_prop)
      (by simpa only [abs_abs] using pair_inner_integrable t δ u)
  refine hasSum_integral_of_dominated_convergence
    (fun n u => ∫ v, |pairReading t u v| * ((δ * (u + v)) ^ (2 * n) / ((2 * n).factorial : ℝ)))
    (fun n => ?_) (fun n => Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun u => (habs u).summable) ?_
    (Eventually.of_forall fun u => ?_)
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => pairReading t p.1 p.2 *
        ((δ * (p.1 + p.2)) ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (Continuous.stronglyMeasurable (by unfold pairReading; fun_prop))).aestronglyMeasurable
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext v
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (δ * (u + v)) ^ (2 * n) / ((2 * n).factorial : ℝ) from
        div_nonneg ((even_two_mul n).pow_nonneg _) (Nat.cast_nonneg _))]
  · have e : (fun u => ∑' n : ℕ, ∫ v, |pairReading t u v| *
        ((δ * (u + v)) ^ (2 * n) / ((2 * n).factorial : ℝ))) =
        fun u => ∫ v, |pairReading t u v| * Real.cosh (δ * (u + v)) :=
      funext fun u => (habs u).tsum_eq
    rw [e]
    set C : ℝ := ∫ v, Real.exp (|δ| * |v|) * |endsClearedKernel v|
    refine ((kernel_weight_integrable |δ|).mul_const C).mono'
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ => |pairReading t p.1 p.2| * Real.cosh (δ * (p.1 + p.2)))
        (Continuous.stronglyMeasurable (by unfold pairReading; fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    have hb := norm_integral_le_of_norm_le
      (f := fun v => |pairReading t u v| * Real.cosh (δ * (u + v)))
      ((kernel_weight_integrable |δ|).const_mul (Real.exp (|δ| * |u|) * |endsClearedKernel u|))
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.cosh_pos _).le)]
        refine le_trans ?_ (pair_bound t δ u v)
        gcongr
        exact cosh_le_exp_abs _)
    rw [integral_const_mul] at hb
    exact hb
  · exact hasSum_integral_cosh_series (g := fun v => pairReading t u v)
      (w := fun v => δ * (u + v)) (by unfold pairReading; fun_prop) (by fun_prop)
      (pair_inner_integrable t δ u)

/-- **F — the depth-`0` weight is the mediator's magnitude**: `foldWeight 0 t = ‖Ξ t‖²`. -/
theorem foldWeight_zero (t : ℝ) : foldWeight 0 t = ‖heatFamily 0 (t : ℂ)‖ ^ 2 := by
  have h := the_fibre_magnitude_is_the_bridge t 0
  rw [Complex.ofReal_zero, zero_mul, sub_zero] at h
  rw [h]
  unfold foldWeight pairBridge
  simp

/-! ## §3 — nonnegative weights put every node at the mediator -/

/-- **The statement**: every fold-depth weight is nonnegative. Not proved here. -/
def FoldWeightsNonneg : Prop := ∀ (n : ℕ) (t : ℝ), 0 ≤ foldWeight n t

/-- The point `t − δi` quarter-turns to the fibre point at height `t` and displacement `δ`. -/
theorem quarterTurn_fibre (t δ : ℝ) :
    RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal.quarterTurn ((t : ℂ) - (δ : ℂ) * I) =
      RET.Convergence.TheReadingAlongAContentsFibre.fibrePoint t δ := by
  apply Complex.ext <;>
    simp [RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal.quarterTurn,
      RET.Convergence.TheReadingAlongAContentsFibre.fibrePoint]

/-- **F — nonnegative fold weights put every node of the fibre at the mediator.** -/
theorem readsNothingOnlyAtTheMediator_of_foldWeightsNonneg (h : FoldWeightsNonneg) :
    RET.Convergence.TheReadingAlongAContentsFibre.ReadsNothingOnlyAtTheMediator := by
  intro t δ hnode
  have h0 : heatFamily 0 ((t : ℂ) - (δ : ℂ) * I) = 0 :=
    (RET.Convergence.TheHeatFamilyOfTheTotal.heatFamily_zero_node_iff _).mpr
      (by rw [quarterTurn_fibre]; exact hnode)
  by_contra hδ
  have hs := the_fibre_magnitude_is_the_fold_series t δ
  rw [h0, norm_zero, zero_pow two_ne_zero] at hs
  have hz := (hasSum_zero_iff_of_nonneg
    (fun n => mul_nonneg (h n t) ((even_two_mul n).pow_nonneg δ))).mp hs
  have hw : ∀ n, foldWeight n t = 0 := fun n =>
    (mul_eq_zero.mp (congrFun hz n)).resolve_right (pow_ne_zero _ hδ)
  have hall : ∀ δ' : ℝ, heatFamily 0 ((t : ℂ) - (δ' : ℂ) * I) = 0 := fun δ' => by
    have hs' := the_fibre_magnitude_is_the_fold_series t δ'
    simp only [hw, zero_mul] at hs'
    have := hs'.unique hasSum_zero
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  have hT : Tendsto (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] (t : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) := by fun_prop
      have h1 : Tendsto (fun δ' : ℝ => (t : ℂ) - (δ' : ℂ) * I) (𝓝 0) (𝓝 (t : ℂ)) := by
        simpa using hc.tendsto 0
      exact h1.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun x hx => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro he
      apply hx
      have := congrArg Complex.im he
      simpa using this
  have hfreq : ∃ᶠ z in 𝓝[≠] (t : ℂ), heatFamily 0 z = 0 :=
    hT.frequently (Eventually.frequently (Eventually.of_forall hall))
  have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun w _ => (RET.Convergence.TheHeatFamilyOfTheTotal.heatFamily_differentiable 0).analyticAt w)
    isPreconnected_univ (Set.mem_univ (t : ℂ)) hfreq
  have hI := hEq (Set.mem_univ (I / 2))
  rw [RET.Convergence.TheTotalIsTheHeatFlowsLimit.heatFamily_zero_at_the_ends] at hI
  norm_num at hI

/-- **F — nonnegative fold weights give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_foldWeightsNonneg (h : FoldWeightsNonneg) : RiemannHypothesis :=
  RET.Convergence.TheReadingAlongAContentsFibre.readsNothingOnlyAtTheMediator_iff_riemannHypothesis.mp
    (readsNothingOnlyAtTheMediator_of_foldWeightsNonneg h)

/-- **F — THE FIBRE MAGNITUDE IS THE BRIDGE AT THE MEDIATOR**: the conjunction of the five results
above. -/
theorem the_fibre_magnitude_is_the_bridge_at_the_mediator :
    (∀ t δ : ℝ,
      ‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2 = ∫ u : ℝ, ∫ v : ℝ, pairBridge t δ u v) ∧
    (∀ t δ : ℝ, HasSum (fun n : ℕ => foldWeight n t * δ ^ (2 * n))
      (‖heatFamily 0 ((t : ℂ) - (δ : ℂ) * I)‖ ^ 2)) ∧
    (∀ t : ℝ, foldWeight 0 t = ‖heatFamily 0 (t : ℂ)‖ ^ 2) ∧
    (FoldWeightsNonneg →
      RET.Convergence.TheReadingAlongAContentsFibre.ReadsNothingOnlyAtTheMediator) ∧
    (FoldWeightsNonneg → RiemannHypothesis) :=
  ⟨the_fibre_magnitude_is_the_bridge, the_fibre_magnitude_is_the_fold_series, foldWeight_zero,
    readsNothingOnlyAtTheMediator_of_foldWeightsNonneg, riemannHypothesis_of_foldWeightsNonneg⟩

/-! ## Axiom footprint -/

#print axioms the_fibre_magnitude_is_the_bridge
#print axioms the_fibre_magnitude_is_the_fold_series
#print axioms foldWeight_zero
#print axioms readsNothingOnlyAtTheMediator_of_foldWeightsNonneg
#print axioms riemannHypothesis_of_foldWeightsNonneg
#print axioms the_fibre_magnitude_is_the_bridge_at_the_mediator

end RET.Convergence.TheFibreMagnitudeIsTheBridgeAtTheMediator
