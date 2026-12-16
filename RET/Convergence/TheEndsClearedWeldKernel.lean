/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEndsClearedWeldKernel — clearing the ends' term from the weld reading: the kernel `g/4 − g''` on
  the half-line, extended evenly, has cosine transform `(¼ + t²) · spectralPoleReading (½ + i t)`

## §1 — the half-line kernel and its terms

On the half-line `w ≥ 0` the weld kernel is read through

  > `g w := 2 e^{w/2} · ω(e^{2w})`

(`ω = TheFoldAtTheJointNode.omega`). For `w > 0`, `weldKernel (−w) = g w` (`weldKernel_neg_eq_g`).
Termwise, `g w = ∑ₙ kₙ w` with `kₙ w = 2 e^{w/2 − Nₙ e^{2w}}`, `Nₙ = π (n+1)²` (`g_eq_tsum`).

## §2 — the termwise derivatives

Every term and its first two derivatives are bounded by one envelope `768 · e^{½ − Nₙ e^{2w}/2}`
(`norm_term_le`, `norm_term1_le`, `norm_term2_le`). On `w > −1` the envelope is dominated by a summable
sequence in `n`, so `g` and its termwise derivative series `gDeriv` are differentiable there, with
derivatives `gDeriv` and `gDeriv2` (`g_hasDerivAt`, `g_deriv_hasDerivAt`). On `w ≥ 0` the envelope is
dominated by `e^{−w/2}` times a summable sequence, so `g`, `gDeriv`, `gDeriv2` are integrable on `(0, ∞)`
and decay there.

## §3 — the slope at `w = 0`

`g w + e^{w/2} = e^{w/2} · heatTrace (e^{2w})` is even in `w` by the exchange law
(`gFull_even`); its derivative at `0` therefore vanishes, so

  > `gDeriv 0 = −½` (`the_kink_at_the_joint_node`).

## §4 — the ends-cleared kernel

`endsClearedKernel v := g |v| / 4 − gDeriv2 |v|`: even (`endsClearedKernel_even`), integrable
(`endsClearedKernel_integrable`), and equal to the explicit series
`∑ₙ kₙ(|v|) · (6 Nₙ e^{2|v|} − 4 Nₙ² e^{4|v|})` (`endsClearedKernel_eq_series`).

## §5 — its cosine transform

Integrating by parts twice on `(0, ∞)` (`integral_gDeriv2_cos`) and using `gDeriv 0 = −½` together with
`TheWeldReadingIsTheCosineTransform.the_weld_reading_is_the_cosine_transform`:

  > `∫ endsClearedKernel v · cos (t v) dv = (¼ + t²) · spectralPoleReading (½ + i t)`
  > (`the_ends_cleared_kernel_reads_the_entire_total`)

for every real `t`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheWeldReadingIsTheCosineTransform
import RET.Convergence.TheFoldAtTheJointNode
import Mathlib

namespace RET.Convergence.TheEndsClearedWeldKernel

open Complex Real MeasureTheory Filter Topology Set
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (heatTrace the_exchange_law endsRemoved)
open RET.Convergence.TheFoldAtTheJointNode (omega omega_hasSum)
open RET.Convergence.TheWeldReadingIsTheCosineTransform
  (weldKernel weldKernel_even weldKernel_im the_weld_reading_is_the_cosine_transform)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading)

/-! ## §1 — the half-line kernel and its terms -/

/-- The rate of the `(n+1)`-th winding pair: `Nₙ = π (n+1)²`. -/
noncomputable def rate (n : ℕ) : ℝ := π * ((n : ℝ) + 1) ^ 2

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem one_le_rate (n : ℕ) : 1 ≤ rate n := by
  unfold rate
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : 3 * ((n : ℝ) + 1) ^ 2 ≤ π * ((n : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  linarith

theorem nat_le_rate (n : ℕ) : (n : ℝ) ≤ rate n := by
  unfold rate
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : 3 * ((n : ℝ) + 1) ^ 2 ≤ π * ((n : ℝ) + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity)
  nlinarith

/-- The half-line kernel: `g w = 2 e^{w/2} ω(e^{2w})`. -/
noncomputable def g (w : ℝ) : ℝ := 2 * Real.exp (w / 2) * omega (Real.exp (2 * w))

/-- The exponent of the `n`-th term. -/
noncomputable def expo (n : ℕ) (w : ℝ) : ℝ := w / 2 - rate n * Real.exp (2 * w)

/-- The derivative of the exponent. -/
noncomputable def slope (n : ℕ) (w : ℝ) : ℝ := 1 / 2 - 2 * rate n * Real.exp (2 * w)

/-- The `n`-th term `kₙ w = 2 e^{w/2 − Nₙ e^{2w}}`. -/
noncomputable def term (n : ℕ) (w : ℝ) : ℝ := 2 * Real.exp (expo n w)

/-- The derivative of the `n`-th term. -/
noncomputable def term1 (n : ℕ) (w : ℝ) : ℝ := 2 * Real.exp (expo n w) * slope n w

/-- The second derivative of the `n`-th term. -/
noncomputable def term2 (n : ℕ) (w : ℝ) : ℝ :=
  2 * Real.exp (expo n w) * (slope n w ^ 2 - 4 * rate n * Real.exp (2 * w))

/-- The termwise derivative series of `g`. -/
noncomputable def gDeriv (w : ℝ) : ℝ := ∑' n, term1 n w

/-- The termwise second-derivative series of `g`. -/
noncomputable def gDeriv2 (w : ℝ) : ℝ := ∑' n, term2 n w

/-- **F — `g` is the sum of its terms.** -/
theorem g_eq_tsum (w : ℝ) : g w = ∑' n, term n w := by
  have h := (omega_hasSum (Real.exp_pos (2 * w))).mul_left (2 * Real.exp (w / 2))
  refine (h.congr_fun fun n => ?_).tsum_eq.symm
  unfold term expo rate
  rw [mul_assoc 2 (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem g_eq_tsum_fun : g = fun w => ∑' n, term n w := funext g_eq_tsum

/-- **F — for `w > 0`, the weld kernel at `−w` is `g w`.** -/
theorem weldKernel_neg_eq_g {w : ℝ} (hw : 0 < w) : weldKernel (-w) = (g w : ℂ) := by
  unfold weldKernel g omega endsRemoved
  have e1 : -(2 * -w) = 2 * w := by ring
  have e2 : -(1 / 2) * -w = w / 2 := by ring
  rw [e1, e2]
  have h1 : Real.exp (2 * w) ∈ Set.Ioi (1 : ℝ) := by
    show 1 < Real.exp (2 * w)
    have := Real.add_one_le_exp (2 * w); linarith
  have h2 : Real.exp (2 * w) ∉ Set.Ioo (0 : ℝ) 1 :=
    fun hm => absurd hm.2 (not_lt.mpr (le_of_lt h1))
  rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
  push_cast
  ring

/-! ## §2 — the termwise derivatives -/

theorem exp_two_mul_hasDerivAt (w : ℝ) :
    HasDerivAt (fun w : ℝ => Real.exp (2 * w)) (Real.exp (2 * w) * 2) w := by
  have h0 : HasDerivAt (fun w : ℝ => 2 * w) (2 * 1) w := (hasDerivAt_id' w).const_mul 2
  exact (h0.exp).congr_deriv (by ring)

theorem expo_hasDerivAt (n : ℕ) (w : ℝ) : HasDerivAt (expo n) (slope n w) w := by
  have h := ((hasDerivAt_id' w).div_const 2).sub ((exp_two_mul_hasDerivAt w).const_mul (rate n))
  unfold expo slope
  exact h.congr_deriv (by ring)

theorem slope_hasDerivAt (n : ℕ) (w : ℝ) :
    HasDerivAt (slope n) (-(4 * rate n * Real.exp (2 * w))) w := by
  have h := (hasDerivAt_const w (1 / 2 : ℝ)).sub
    ((exp_two_mul_hasDerivAt w).const_mul (2 * rate n))
  have e : slope n = fun w => 1 / 2 - 2 * rate n * Real.exp (2 * w) := rfl
  rw [e]
  exact h.congr_deriv (by ring)

theorem term_hasDerivAt (n : ℕ) (w : ℝ) : HasDerivAt (term n) (term1 n w) w := by
  have h := ((expo_hasDerivAt n w).exp).const_mul 2
  have e : term n = fun w => 2 * Real.exp (expo n w) := rfl
  rw [e]
  unfold term1
  exact h.congr_deriv (by ring)

theorem term1_hasDerivAt (n : ℕ) (w : ℝ) : HasDerivAt (term1 n) (term2 n w) w := by
  have h := (((expo_hasDerivAt n w).exp).const_mul 2).mul (slope_hasDerivAt n w)
  have e : term1 n = fun w => 2 * Real.exp (expo n w) * slope n w := rfl
  rw [e]
  unfold term2
  exact h.congr_deriv (by ring)

theorem term2_continuous (n : ℕ) : Continuous (term2 n) := by
  unfold term2 expo slope
  fun_prop

/-- The envelope of the `n`-th term and its first two derivatives. -/
noncomputable def envelope (n : ℕ) (w : ℝ) : ℝ :=
  768 * Real.exp (1 / 2 - rate n * Real.exp (2 * w) / 2)

/-- The polynomial-times-Gaussian estimate behind the envelope. -/
theorem envelope_aux {a X c : ℝ} (hX : 0 ≤ X) (ha : a ≤ 1 + X) (hc0 : 0 ≤ c)
    (hc : c ≤ 8 * (1 + X) ^ 2) :
    2 * (a * Real.exp (-X)) * c ≤ 768 * Real.exp (1 / 2 - X / 2) := by
  have hE : 0 < Real.exp (-X) := Real.exp_pos _
  have hf : ((1 + X) / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp ((1 + X) / 2) :=
    Real.pow_div_factorial_le_exp ((1 + X) / 2) (by linarith) 3
  have hP3 : (1 + X) ^ 3 ≤ 48 * Real.exp ((1 + X) / 2) := by
    norm_num [Nat.factorial] at hf
    nlinarith
  have he : Real.exp ((1 + X) / 2) * Real.exp (-X) = Real.exp (1 / 2 - X / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc 2 * (a * Real.exp (-X)) * c
      ≤ 2 * ((1 + X) * Real.exp (-X)) * (8 * (1 + X) ^ 2) :=
        mul_le_mul (by nlinarith) hc hc0 (by positivity)
    _ = 16 * ((1 + X) ^ 3 * Real.exp (-X)) := by ring
    _ ≤ 16 * (48 * Real.exp ((1 + X) / 2) * Real.exp (-X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP3 hE.le) (by norm_num)
    _ = 768 * Real.exp (1 / 2 - X / 2) := by rw [mul_assoc 48, he]; ring

theorem exp_expo_eq (n : ℕ) (w : ℝ) :
    Real.exp (expo n w) = Real.exp (w / 2) * Real.exp (-(rate n * Real.exp (2 * w))) := by
  unfold expo; rw [sub_eq_add_neg, Real.exp_add]

theorem exp_half_le (n : ℕ) (w : ℝ) : Real.exp (w / 2) ≤ 1 + rate n * Real.exp (2 * w) := by
  have hr := one_le_rate n
  have hy := Real.exp_pos (2 * w)
  have hry : Real.exp (2 * w) ≤ rate n * Real.exp (2 * w) := by nlinarith
  rcases le_total w 0 with h | h
  · have : Real.exp (w / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have : Real.exp (w / 2) ≤ Real.exp (2 * w) := Real.exp_le_exp.mpr (by linarith)
    linarith

theorem envelope_bound (n : ℕ) (w : ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ 8 * (1 + rate n * Real.exp (2 * w)) ^ 2) :
    2 * Real.exp (expo n w) * c ≤ envelope n w := by
  rw [exp_expo_eq]
  unfold envelope
  exact envelope_aux (by have := rate_pos n; positivity) (exp_half_le n w)
    hc0 hc

theorem slope_eq (n : ℕ) (w : ℝ) : slope n w = 1 / 2 - 2 * (rate n * Real.exp (2 * w)) := by
  unfold slope; ring

theorem norm_term_le (n : ℕ) (w : ℝ) : ‖term n w‖ ≤ envelope n w := by
  have hX : 0 ≤ rate n * Real.exp (2 * w) := by have := rate_pos n; positivity
  rw [Real.norm_eq_abs, abs_of_pos (by unfold term; positivity)]
  have := envelope_bound n w (c := 1) zero_le_one (by nlinarith)
  unfold term; linarith

theorem norm_term1_le (n : ℕ) (w : ℝ) : ‖term1 n w‖ ≤ envelope n w := by
  have hX : 0 ≤ rate n * Real.exp (2 * w) := by have := rate_pos n; positivity
  rw [Real.norm_eq_abs]
  unfold term1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (expo n w))]
  refine envelope_bound n w (abs_nonneg _) ?_
  rw [slope_eq, abs_le]
  constructor <;> nlinarith

theorem norm_term2_le (n : ℕ) (w : ℝ) : ‖term2 n w‖ ≤ envelope n w := by
  have hX : 0 ≤ rate n * Real.exp (2 * w) := by have := rate_pos n; positivity
  rw [Real.norm_eq_abs]
  unfold term2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (expo n w))]
  refine envelope_bound n w (abs_nonneg _) ?_
  rw [slope_eq, abs_le, show 4 * rate n * Real.exp (2 * w) = 4 * (rate n * Real.exp (2 * w)) by ring]
  constructor <;> nlinarith

/-- `∑ₙ e^{b − c Nₙ}` converges for `c > 0`. -/
theorem summable_rate (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (b - c * rate n)) := by
  have h := (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc) nat_le_rate).mul_left
    (Real.exp b)
  refine h.congr fun n => ?_
  rw [← Real.exp_add]; ring_nf

theorem summable_envelope (w : ℝ) : Summable (fun n => envelope n w) :=
  ((summable_rate (1 / 2) (by positivity : 0 < Real.exp (2 * w) / 2)).mul_left 768).congr
    fun n => by unfold envelope; congr 2; ring

theorem summable_term (w : ℝ) : Summable (fun n => term n w) :=
  (summable_envelope w).of_norm_bounded (fun n => norm_term_le n w)

theorem summable_term1 (w : ℝ) : Summable (fun n => term1 n w) :=
  (summable_envelope w).of_norm_bounded (fun n => norm_term1_le n w)

theorem summable_term2 (w : ℝ) : Summable (fun n => term2 n w) :=
  (summable_envelope w).of_norm_bounded (fun n => norm_term2_le n w)

/-- The dominating sequence on `w > −1`. -/
noncomputable def uD (n : ℕ) : ℝ := 768 * Real.exp (1 / 2 - Real.exp (-2) / 2 * rate n)

theorem summable_uD : Summable uD :=
  (summable_rate (1 / 2) (by positivity : 0 < Real.exp (-2) / 2)).mul_left 768

theorem envelope_le_uD (n : ℕ) {w : ℝ} (hw : w ∈ Set.Ioi (-1 : ℝ)) : envelope n w ≤ uD n := by
  unfold envelope uD
  have hr := rate_pos n
  have hy : Real.exp (-2) ≤ Real.exp (2 * w) := Real.exp_le_exp.mpr (by simp at hw; linarith)
  have := mul_le_mul_of_nonneg_left hy hr.le
  gcongr
  linarith

/-- The dominating sequence on `w ≥ 0` (times `e^{−w/2}`). -/
noncomputable def uI (n : ℕ) : ℝ := 768 * Real.exp (1 / 2 - 1 / 4 * rate n)

theorem summable_uI : Summable uI :=
  (summable_rate (1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)).mul_left 768

theorem envelope_le_uI (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    envelope n w ≤ uI n * Real.exp (-(1 / 2) * w) := by
  unfold envelope uI
  rw [mul_assoc, ← Real.exp_add]
  have hr := one_le_rate n
  have hy : 2 * w + 1 ≤ Real.exp (2 * w) := Real.add_one_le_exp _
  have hry : 0 ≤ (rate n - 1) * (Real.exp (2 * w) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  gcongr
  nlinarith

/-- **F — `g` is differentiable on `w > −1`, with derivative its termwise derivative series.** -/
theorem g_hasDerivAt {w : ℝ} (hw : -1 < w) : HasDerivAt g (gDeriv w) w := by
  rw [g_eq_tsum_fun]
  exact hasDerivAt_tsum_of_isPreconnected summable_uD isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => term_hasDerivAt n y) (fun n y hy => (norm_term1_le n y).trans (envelope_le_uD n hy))
    (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num) (summable_term 0) hw

/-- **F — `gDeriv` is differentiable on `w > −1`, with derivative the second series.** -/
theorem g_deriv_hasDerivAt {w : ℝ} (hw : -1 < w) : HasDerivAt gDeriv (gDeriv2 w) w :=
  hasDerivAt_tsum_of_isPreconnected summable_uD isOpen_Ioi isPreconnected_Ioi
    (fun n y _ => term1_hasDerivAt n y) (fun n y hy => (norm_term2_le n y).trans (envelope_le_uD n hy))
    (show (0 : ℝ) ∈ Set.Ioi (-1) by norm_num) (summable_term1 0) hw

theorem gDeriv2_continuousOn : ContinuousOn gDeriv2 (Set.Ioi (-1)) :=
  continuousOn_tsum (fun n => (term2_continuous n).continuousOn) summable_uD
    (fun n _ hy => (norm_term2_le n _).trans (envelope_le_uD n hy))

/-- A series dominated termwise by the envelope decays like `e^{−w/2}` on `w ≥ 0`. -/
theorem series_tail {f : ℕ → ℝ → ℝ} (hb : ∀ n w, ‖f n w‖ ≤ envelope n w) {w : ℝ} (hw : 0 ≤ w) :
    ‖∑' n, f n w‖ ≤ (∑' n, uI n) * Real.exp (-(1 / 2) * w) :=
  tsum_of_norm_bounded (summable_uI.hasSum.mul_right _)
    (fun n => (hb n w).trans (envelope_le_uI n hw))

theorem series_integrableOn {f : ℕ → ℝ → ℝ} (hb : ∀ n w, ‖f n w‖ ≤ envelope n w)
    (hcont : ContinuousOn (fun w => ∑' n, f n w) (Set.Ioi 0)) :
    IntegrableOn (fun w => ∑' n, f n w) (Set.Ioi 0) :=
  Integrable.mono' (Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)) _)
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hw => series_tail hb (le_of_lt hw))

theorem g_continuousOn : ContinuousOn g (Set.Ioi (-1)) :=
  fun _ hw => (g_hasDerivAt hw).continuousAt.continuousWithinAt

theorem gDeriv_continuousOn : ContinuousOn gDeriv (Set.Ioi (-1)) :=
  fun _ hw => (g_deriv_hasDerivAt hw).continuousAt.continuousWithinAt

theorem Ioi_zero_sub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-1) := Set.Ioi_subset_Ioi (by norm_num)

theorem g_integrableOn : IntegrableOn g (Set.Ioi 0) := by
  have h := series_integrableOn norm_term_le (g_eq_tsum_fun ▸ g_continuousOn.mono Ioi_zero_sub)
  rwa [← g_eq_tsum_fun] at h

theorem gDeriv_integrableOn : IntegrableOn gDeriv (Set.Ioi 0) :=
  series_integrableOn norm_term1_le (gDeriv_continuousOn.mono Ioi_zero_sub)

theorem gDeriv2_integrableOn : IntegrableOn gDeriv2 (Set.Ioi 0) :=
  series_integrableOn norm_term2_le (gDeriv2_continuousOn.mono Ioi_zero_sub)

theorem tendsto_exp_neg_half : Tendsto (fun w : ℝ => Real.exp (-(1 / 2) * w)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))

/-- A bounded factor times a series dominated by the envelope tends to `0` at `∞`. -/
theorem bdd_mul_series_tendsto {f : ℕ → ℝ → ℝ} (hb : ∀ n w, ‖f n w‖ ≤ envelope n w)
    {h : ℝ → ℝ} (hh : ∀ w, |h w| ≤ 1) :
    Tendsto (fun w => h w * ∑' n, f n w) atTop (𝓝 0) := by
  have hlim := tendsto_exp_neg_half.const_mul (∑' n, uI n)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [norm_mul, Real.norm_eq_abs (h w)]
  calc |h w| * ‖∑' n, f n w‖ ≤ 1 * ‖∑' n, f n w‖ :=
        mul_le_mul_of_nonneg_right (hh w) (norm_nonneg _)
    _ ≤ (∑' n, uI n) * Real.exp (-(1 / 2) * w) := by rw [one_mul]; exact series_tail hb hw

/-! ## §3 — the slope at `w = 0` -/

/-- `g` with the bedrock term `e^{w/2}` restored. -/
noncomputable def gFull (w : ℝ) : ℝ := g w + Real.exp (w / 2)

theorem gFull_eq (w : ℝ) : gFull w = Real.exp (w / 2) * heatTrace (Real.exp (2 * w)) := by
  unfold gFull g omega; ring

/-- **F — `gFull` is even**, by the exchange law. -/
theorem gFull_even (w : ℝ) : gFull (-w) = gFull w := by
  rw [gFull_eq, gFull_eq]
  have hx : 0 < Real.exp (2 * w) := Real.exp_pos _
  have e1 : Real.exp (2 * -w) = 1 / Real.exp (2 * w) := by
    rw [show 2 * -w = -(2 * w) by ring, Real.exp_neg, one_div]
  have e2 : Real.exp (2 * w) ^ (1 / 2 : ℝ) = Real.exp w := by
    rw [← Real.exp_mul]; ring_nf
  rw [e1, the_exchange_law hx, e2, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **F — THE SLOPE AT THE JOINT NODE.** `gDeriv 0 = −½`. -/
theorem the_kink_at_the_joint_node : gDeriv 0 = -1 / 2 := by
  have hexp : HasDerivAt (fun w : ℝ => Real.exp (w / 2)) (1 / 2) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).div_const 2).exp
    exact h.congr_deriv (by simp)
  have hF : HasDerivAt gFull (gDeriv 0 + 1 / 2) 0 :=
    (g_hasDerivAt (by norm_num)).add hexp
  have hF0 : HasDerivAt gFull (gDeriv 0 + 1 / 2) (-(0 : ℝ)) := by rwa [neg_zero]
  have hcomp := hF0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have he : gFull ∘ Neg.neg = gFull := funext fun w => gFull_even w
  rw [he] at hcomp
  have := hF.unique hcomp
  linarith

/-! ## §4 — the ends-cleared kernel -/

/-- The ends-cleared kernel on the half-line: `g/4 − g''`. -/
noncomputable def Phalf (w : ℝ) : ℝ := g w / 4 - gDeriv2 w

/-- The **ends-cleared weld kernel**: `Phalf |v|`. -/
noncomputable def endsClearedKernel (v : ℝ) : ℝ := Phalf |v|

/-- **F — the ends-cleared kernel is even.** -/
theorem endsClearedKernel_even (v : ℝ) : endsClearedKernel (-v) = endsClearedKernel v := by
  unfold endsClearedKernel; rw [abs_neg]

theorem Phalf_integrableOn : IntegrableOn Phalf (Set.Ioi 0) :=
  (g_integrableOn.div_const 4).sub gDeriv2_integrableOn

/-- **F — the ends-cleared kernel is integrable.** -/
theorem endsClearedKernel_integrable : Integrable endsClearedKernel := by
  have hf : IntegrableOn (fun x => Phalf |x|) (Set.Ioi 0) :=
    Phalf_integrableOn.congr_fun (fun x hx => by
      rw [abs_of_pos (show (0 : ℝ) < x from hx)]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x => Phalf |x|) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hf
  have h := int_Iic.union hf
  rw [Set.Iic_union_Ioi, integrableOn_univ] at h
  exact h

/-- **F — the ends-cleared kernel as an explicit series.** -/
theorem endsClearedKernel_eq_series (v : ℝ) :
    endsClearedKernel v = ∑' n, term n |v| *
      (6 * rate n * Real.exp (2 * |v|) - 4 * rate n ^ 2 * Real.exp (2 * |v|) ^ 2) := by
  unfold endsClearedKernel Phalf gDeriv2
  rw [g_eq_tsum, ← tsum_div_const, ← (summable_term |v|).div_const 4 |>.tsum_sub (summable_term2 |v|)]
  congr 1
  funext n
  unfold term term2 slope
  ring

/-! ## §5 — the cosine transform -/

theorem cos_mul_hasDerivAt (t w : ℝ) :
    HasDerivAt (fun w : ℝ => Real.cos (t * w)) (-Real.sin (t * w) * t) w :=
  (((hasDerivAt_id' w).const_mul t).cos).congr_deriv (by ring)

theorem sin_mul_hasDerivAt (t w : ℝ) :
    HasDerivAt (fun w : ℝ => Real.sin (t * w)) (Real.cos (t * w) * t) w :=
  (((hasDerivAt_id' w).const_mul t).sin).congr_deriv (by ring)

theorem bdd_mul_integrableOn {F h : ℝ → ℝ} (hF : IntegrableOn F (Set.Ioi 0)) (hc : Continuous h)
    {c : ℝ} (hb : ∀ w, |h w| ≤ c) : IntegrableOn (fun w => h w * F w) (Set.Ioi 0) :=
  hF.bdd_mul (c := c) hc.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb w)

/-- **F — two integrations by parts.** -/
theorem integral_gDeriv2_cos (t : ℝ) :
    (∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * gDeriv2 w) =
      -gDeriv 0 - t ^ 2 * ∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * g w := by
  have hm1 : ∀ w, |-Real.sin (t * w) * t| ≤ |t| := fun w => by
    rw [abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hm2 : ∀ w, |Real.cos (t * w) * t| ≤ |t| := fun w => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  -- first integration by parts: u = cos (t·), v = gDeriv
  have ibp1 := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun w => Real.cos (t * w)) (v := gDeriv)
    (u' := fun w => -Real.sin (t * w) * t) (v' := gDeriv2)
    (a' := Real.cos (t * 0) * gDeriv 0) (b' := 0)
    (fun w _ => cos_mul_hasDerivAt t w)
    (fun w hw => g_deriv_hasDerivAt (by simp at hw; linarith))
    (bdd_mul_integrableOn gDeriv2_integrableOn (by fun_prop)
      (fun w => Real.abs_cos_le_one _))
    (bdd_mul_integrableOn gDeriv_integrableOn (by fun_prop) hm1)
    (((Continuous.continuousAt (by fun_prop)).mul
      (g_deriv_hasDerivAt (by norm_num : (-1 : ℝ) < 0)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
    (by
      have := bdd_mul_series_tendsto norm_term1_le (h := fun w => Real.cos (t * w))
        (fun w => Real.abs_cos_le_one _)
      exact this)
  -- second integration by parts: u = sin (t·), v = g
  have ibp2 := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun w => Real.sin (t * w)) (v := g)
    (u' := fun w => Real.cos (t * w) * t) (v' := gDeriv)
    (a' := Real.sin (t * 0) * g 0) (b' := 0)
    (fun w _ => sin_mul_hasDerivAt t w)
    (fun w hw => g_hasDerivAt (by simp at hw; linarith))
    (bdd_mul_integrableOn gDeriv_integrableOn (by fun_prop)
      (fun w => Real.abs_sin_le_one _))
    (bdd_mul_integrableOn g_integrableOn (by fun_prop) hm2)
    (((Continuous.continuousAt (by fun_prop)).mul
      (g_hasDerivAt (by norm_num : (-1 : ℝ) < 0)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds)
    (by
      have := bdd_mul_series_tendsto norm_term_le (h := fun w => Real.sin (t * w))
        (fun w => Real.abs_sin_le_one _)
      rw [g_eq_tsum_fun]
      exact this)
  have e1 : (∫ w in Set.Ioi (0 : ℝ), -Real.sin (t * w) * t * gDeriv w)
      = -t * ∫ w in Set.Ioi (0 : ℝ), Real.sin (t * w) * gDeriv w := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  have e2 : (∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * t * g w)
      = t * ∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * g w := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [ibp1, e1, ibp2, e2]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul]
  ring

/-- **F — the half-line identity.** -/
theorem integral_Phalf_cos (t : ℝ) :
    (∫ w in Set.Ioi (0 : ℝ), Phalf w * Real.cos (t * w)) =
      (1 / 4 + t ^ 2) * (∫ w in Set.Ioi (0 : ℝ), g w * Real.cos (t * w)) - 1 / 2 := by
  have i1 := bdd_mul_integrableOn g_integrableOn (c := 1) (h := fun w => Real.cos (t * w))
    (by fun_prop) (fun w => Real.abs_cos_le_one _)
  have i2 := bdd_mul_integrableOn gDeriv2_integrableOn (c := 1) (h := fun w => Real.cos (t * w))
    (by fun_prop) (fun w => Real.abs_cos_le_one _)
  have hsplit : (∫ w in Set.Ioi (0 : ℝ), Phalf w * Real.cos (t * w)) =
      (1 / 4) * (∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * g w)
        - ∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * gDeriv2 w := by
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
    congr 1; funext w; unfold Phalf; ring
  have hcomm : (∫ w in Set.Ioi (0 : ℝ), g w * Real.cos (t * w))
      = ∫ w in Set.Ioi (0 : ℝ), Real.cos (t * w) * g w := by
    congr 1; funext w; ring
  rw [hsplit, integral_gDeriv2_cos, the_kink_at_the_joint_node, hcomm]
  ring

/-- **F — the weld reading's integral, folded onto the half-line.** -/
theorem weld_integral_eq_half (t : ℝ) :
    (∫ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ)) =
      2 * ((∫ w in Set.Ioi (0 : ℝ), g w * Real.cos (t * w) : ℝ) : ℂ) := by
  set h : ℝ → ℝ := fun w => (weldKernel (-w)).re * Real.cos (t * w) with hh
  have key : ∀ v : ℝ, weldKernel v * (Real.cos (t * v) : ℂ) = ((h |v| : ℝ) : ℂ) := by
    intro v
    have hre : ∀ x, weldKernel x = (((weldKernel x).re : ℝ) : ℂ) := fun x =>
      Complex.ext (by simp) (by simp [weldKernel_im])
    have hab : weldKernel (-|v|) = weldKernel v ∧ Real.cos (t * |v|) = Real.cos (t * v) := by
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv]; exact ⟨weldKernel_even v, rfl⟩
      · rw [abs_of_nonpos hv, neg_neg, mul_neg, Real.cos_neg]; exact ⟨rfl, rfl⟩
    simp only [hh]
    rw [hab.1, hab.2, Complex.ofReal_mul, ← hre]
  simp_rw [key]
  rw [integral_complex_ofReal (f := fun v => h |v|), integral_comp_abs (f := h)]
  have hcongr : (∫ w in Set.Ioi (0 : ℝ), h w) = ∫ w in Set.Ioi (0 : ℝ), g w * Real.cos (t * w) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw => by
      simp only [hh]
      rw [weldKernel_neg_eq_g hw, Complex.ofReal_re]
  rw [hcongr]
  push_cast
  ring

/-- **F (capstone) — THE ENDS-CLEARED KERNEL READS THE ENTIRE TOTAL.** For every real `t`, the cosine
transform of the ends-cleared kernel is `(¼ + t²) · spectralPoleReading (½ + i t)`. -/
theorem the_ends_cleared_kernel_reads_the_entire_total (t : ℝ) :
    (∫ v : ℝ, (endsClearedKernel v : ℂ) * (Real.cos (t * v) : ℂ)) =
      (1 / 4 + (t : ℂ) ^ 2) * spectralPoleReading (1 / 2 + t * I) := by
  have hq : (1 / 4 + (t : ℂ) ^ 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    norm_num at this; nlinarith [sq_nonneg t]
  have hcos : ∀ v : ℝ, (endsClearedKernel v : ℂ) * (Real.cos (t * v) : ℂ)
      = (((fun w => Phalf w * Real.cos (t * w)) |v| : ℝ) : ℂ) := by
    intro v
    have hc : Real.cos (t * |v|) = Real.cos (t * v) := by
      rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hv]
      · rw [abs_of_nonpos hv, mul_neg, Real.cos_neg]
    simp only [endsClearedKernel, hc]
    push_cast; ring
  simp_rw [hcos]
  rw [integral_complex_ofReal (f := fun v => Phalf |v| * Real.cos (t * |v|)),
    integral_comp_abs (f := fun w => Phalf w * Real.cos (t * w)), integral_Phalf_cos,
    the_weld_reading_is_the_cosine_transform, weld_integral_eq_half,
    mul_sub ((1 / 4 : ℂ) + (t : ℂ) ^ 2), mul_one_div_cancel hq]
  push_cast
  ring

/-! ## Axiom footprint -/

#print axioms g_eq_tsum
#print axioms weldKernel_neg_eq_g
#print axioms g_hasDerivAt
#print axioms g_deriv_hasDerivAt
#print axioms gFull_even
#print axioms the_kink_at_the_joint_node
#print axioms endsClearedKernel_even
#print axioms endsClearedKernel_integrable
#print axioms endsClearedKernel_eq_series
#print axioms integral_gDeriv2_cos
#print axioms integral_Phalf_cos
#print axioms weld_integral_eq_half
#print axioms the_ends_cleared_kernel_reads_the_entire_total

end RET.Convergence.TheEndsClearedWeldKernel
