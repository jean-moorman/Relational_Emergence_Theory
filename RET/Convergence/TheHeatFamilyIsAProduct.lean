/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHeatFamilyIsAProduct — every member of the heat family is `c · z^{2m} · ∏ₖ (1 − z²/wₖ)`
  over the nonzero zeros `wₖ` of its reading in `w = z²`

## §1 — the cosine transform of a profile with the kernel's decay

`cosTransform f z := ∫ f v · cos(z v)`. If `f` is continuous and
`|f v| ≤ C e^{a v² + b|v| − e^{2|v|}/4}`, every weight `e^{α|v|} |f v|` is integrable
(`dominated_of_decay`), so `cosTransform f` is entire (`cosTransform_differentiable`); it is even
(`cosTransform_even`).

## §2 — the transform as a function of `w = z²`

`cosSquare f w := cosTransform f (w^{1/2})` at the principal square root. Any square root of `w`
gives the same value (`cosSquare_of_sq`), so `cosSquare f (z²) = cosTransform f z` for every `z`
(`cosSquare_sq`) and `cosSquare f (w̄) = conj (cosSquare f w)` (`cosSquare_conj`). Off `0`,
`cosSquare f` is `cosTransform f` composed with a holomorphic square root (the principal one on the
slit plane, `i·(−w)^{1/2}` where `−w` is in it); at `0` it is continuous; so it is entire
(`cosSquare_differentiable`).

## §3 — growth of order `3/4` in `w`

From `cosTransform_bound`, `|Im w^{1/2}| ≤ ‖w‖^{1/2}` and `y log(y + 2) ≤ 2 + 4 ‖w‖^{3/4}` for
`0 ≤ y ≤ ‖w‖^{1/2}` (`log_growth_le`): `‖cosSquare f w‖ ≤ A e^{B ‖w‖^{3/4}}` (`cosSquare_growth`; the proof takes `B = 24`).

## §4 — a nonzero profile has a nonzero transform

For even `f`, Mathlib's Fourier transform of `v ↦ f v` at `ξ` is `cosTransform f (2πξ)`; if
`cosTransform f` vanished identically, Fourier inversion (`Continuous.fourierInv_fourier_eq`) would
make `f` zero (`cosTransform_ne_zero`).

## §5 — the product

For `f` continuous, even, not identically zero, with the decay of §1, Mathlib-only genus-0
factorization (`entire_of_order_lt_one_is_a_product`) applied to `cosSquare f`, read at `w = z²`:

  > `∫ f v · cos(z v) = c · z^{2m} · ∏ₖ (1 − z²/wₖ)`, `c ≠ 0`, `∑ₖ 1/|wₖ| < ∞`, the product
  > converging locally uniformly in `z` (`cosTransform_is_a_product`),

with `wₖ` the nonzero zeros of `cosSquare f` by multiplicity and `m` its order at `0`.

## §6 — the heat family

The heat profile `e^{t v²} · endsClearedKernel v` is continuous, even, has the decay of §1
(`heatProfile_decay`), and is not identically zero, since `heatFamily 0 (I/2) = −1`
(`endsClearedKernel_ne_zero`). Hence no member of the heat family vanishes identically
(`heatFamily_ne_zero`); `heatSquare t w := heatFamily t (w^{1/2})` is `cosSquare` of the heat profile
(`heatSquare_eq_cosSquare`), with `heatSquare t (z²) = heatFamily t z`, entire, of growth
`e^{B ‖w‖^{3/4}}`, not identically zero, its zeros being exactly the squares of the zeros of `heatFamily t`
(`heatSquare_eq_zero_iff`); and every member is `c · z^{2m} · ∏ₖ (1 − z²/wₖ)` over the nonzero zeros
`wₖ` of `heatSquare t`, counted with multiplicity (`heatFamily_is_a_product`). The capstone `the_heat_family_is_a_product` collects these.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFamilyHasOrderOne
import RET.Convergence.EntireOfOrderLessThanOneIsAProduct
import RET.Convergence.TheTotalIsTheHeatFlowsLimit
import Mathlib

namespace RET.Convergence.TheHeatFamilyIsAProduct

open Complex MeasureTheory Filter Topology Set
open RET.Convergence.TheEndsClearedWeldKernel (endsClearedKernel endsClearedKernel_even)
open RET.Convergence.TheHeatFamilyOfTheTotal (heatFamily Dominated hasDerivAt_cosIntegral
  decayConst endsClearedKernel_continuous)
open RET.Convergence.TheHeatFamilyHasOrderOne (exponent_split cosTransform_bound heatProfile_decay)
open RET.Convergence.EntireOfOrderLessThanOneIsAProduct (zeroIndex zeroIndex.point
  entire_of_order_lt_one_is_a_product)

/-! ## §1 — the cosine transform of a profile with the kernel's decay -/

/-- The cosine transform of a real profile. -/
noncomputable def cosTransform (f : ℝ → ℝ) (z : ℂ) : ℂ := ∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v)

section General

variable {f : ℝ → ℝ} {C a b : ℝ}

theorem dominated_of_decay (hf : Continuous f)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :
    Dominated f := by
  refine ⟨hf, fun α => ?_⟩
  set K₀ := (b + α) ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2
  have hG : Integrable (fun v : ℝ => |C| * Real.exp K₀ * Real.exp (-1 * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine hG.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  have hex := exponent_split a (b + α) (y := 0) le_rfl (abs_nonneg v)
  rw [sq_abs] at hex
  simp only [zero_mul, add_zero, mul_zero, zero_add, Real.norm_eq_abs] at hex ⊢
  rw [abs_of_nonneg (by positivity)]
  calc Real.exp (α * |v|) * |f v|
      ≤ Real.exp (α * |v|) * (|C| * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :=
        mul_le_mul_of_nonneg_left ((hdecay v).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = |C| * Real.exp (a * v ^ 2 + (b + α) * |v| - Real.exp (2 * |v|) / 4) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
    _ ≤ |C| * Real.exp (K₀ - v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simp only [K₀]; linarith)) (abs_nonneg _)
    _ = |C| * Real.exp K₀ * Real.exp (-1 * v ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem cosTransform_differentiable (hd : Dominated f) : Differentiable ℂ (cosTransform f) :=
  fun z => (hasDerivAt_cosIntegral hd z).differentiableAt

theorem cosTransform_even (z : ℂ) : cosTransform f (-z) = cosTransform f z := by
  unfold cosTransform
  congr 1; funext v
  rw [neg_mul, Complex.cos_neg]

end General

/-! ## §2 — the transform as a function of `w = z²` -/

/-- The cosine transform of `f` as a function of `w = z²`, at the principal square root of `w`. -/
noncomputable def cosSquare (f : ℝ → ℝ) (w : ℂ) : ℂ :=
  ∫ v : ℝ, (f v : ℂ) * Complex.cos (w ^ (2⁻¹ : ℂ) * v)

theorem cosSquare_eq (f : ℝ → ℝ) (w : ℂ) : cosSquare f w = cosTransform f (w ^ (2⁻¹ : ℂ)) := rfl

theorem cpow_half_sq (w : ℂ) : (w ^ (2⁻¹ : ℂ)) ^ 2 = w := by
  simp

/-- Any square root of `w` reads the same value. -/
theorem cosSquare_of_sq (f : ℝ → ℝ) {w r : ℂ} (hr : r ^ 2 = w) :
    cosSquare f w = cosTransform f r := by
  have h2 : (w ^ (2⁻¹ : ℂ)) ^ 2 = r ^ 2 := by rw [cpow_half_sq, hr]
  rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
  · rw [cosSquare_eq, h]
  · rw [cosSquare_eq, h, cosTransform_even]

theorem cosSquare_sq (f : ℝ → ℝ) (z : ℂ) : cosSquare f (z ^ 2) = cosTransform f z :=
  cosSquare_of_sq f rfl

theorem cosSquare_conj (f : ℝ → ℝ) (w : ℂ) :
    cosSquare f (starRingEnd ℂ w) = starRingEnd ℂ (cosSquare f w) := by
  rw [cosSquare_of_sq f (r := starRingEnd ℂ (w ^ (2⁻¹ : ℂ))) (by rw [← map_pow, cpow_half_sq]),
    cosSquare_eq]
  unfold cosTransform
  refine Eq.trans ?_ integral_conj
  congr 1; funext v
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

theorem cosSquare_differentiable {f : ℝ → ℝ} (hd : Dominated f) :
    Differentiable ℂ (cosSquare f) := by
  have hF := cosTransform_differentiable hd
  have hoff : DifferentiableOn ℂ (cosSquare f) (univ \ {0}) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.2
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases mem_slitPlane_or_neg_mem_slitPlane hw0 with hs | hs
    · have : cosSquare f = fun w => cosTransform f (w ^ (2⁻¹ : ℂ)) := rfl
      rw [this]
      exact (hF _).comp w (differentiableAt_id.cpow_const hs)
    · have : cosSquare f = fun w => cosTransform f (I * (-w) ^ (2⁻¹ : ℂ)) := by
        funext u
        exact cosSquare_of_sq f (by rw [mul_pow, cpow_half_sq, I_sq]; ring)
      rw [this]
      exact (hF _).comp w ((differentiableAt_id.neg.cpow_const hs).const_mul I)
  have hcont : ContinuousAt (cosSquare f) 0 := by
    have : cosSquare f = fun w => cosTransform f (w ^ (2⁻¹ : ℂ)) := rfl
    rw [this]
    exact hF.continuous.continuousAt.comp
      (continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num))
  have := (differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).mp ⟨hoff, hcont⟩
  exact differentiableOn_univ.mp this

/-! ## §3 — growth of order `3/4` in `w` -/

theorem log_growth_le {ρ y : ℝ} (hρ : 0 ≤ ρ) (hy0 : 0 ≤ y) (hy : y ≤ ρ ^ (1 / 2 : ℝ)) :
    y * Real.log (y + 2) ≤ 2 + 4 * ρ ^ (3 / 4 : ℝ) := by
  set s := ρ ^ (1 / 2 : ℝ)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hρ _
  have hρ34 : 0 ≤ ρ ^ (3 / 4 : ℝ) := Real.rpow_nonneg hρ _
  have hmono : y * Real.log (y + 2) ≤ s * Real.log (s + 2) :=
    mul_le_mul hy (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) hs0
  refine hmono.trans ?_
  rcases le_or_gt s 1 with h1 | h1
  · have hl : Real.log (s + 2) ≤ s + 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s + 2); linarith
    have hl0 : 0 ≤ Real.log (s + 2) := Real.log_nonneg (by linarith)
    nlinarith
  · have hρpos : 0 < ρ := by
      rcases hρ.eq_or_lt with h | h
      · simp only [s, ← h] at h1; rw [Real.zero_rpow (by norm_num)] at h1; linarith
      · exact h
    have hl : Real.log (s + 2) ≤ (s + 2) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have h4 : (s + 2) ^ (1 / 2 : ℝ) ≤ 2 * s ^ (1 / 2 : ℝ) := by
      calc (s + 2) ^ (1 / 2 : ℝ) ≤ (4 * s) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ = 4 ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hs0
        _ = 2 * s ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hss : s * s ^ (1 / 2 : ℝ) = ρ ^ (3 / 4 : ℝ) := by
      simp only [s]
      rw [← Real.rpow_mul hρ, ← Real.rpow_add hρpos]; norm_num
    have : Real.log (s + 2) ≤ 4 * s ^ (1 / 2 : ℝ) := by linarith
    calc s * Real.log (s + 2) ≤ s * (4 * s ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left this hs0
      _ = 4 * ρ ^ (3 / 4 : ℝ) := by rw [← hss]; ring
      _ ≤ 2 + 4 * ρ ^ (3 / 4 : ℝ) := by linarith

theorem cosSquare_growth {f : ℝ → ℝ} {C a b : ℝ}
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) :
    ∃ A B : ℝ, ∀ w : ℂ, ‖cosSquare f w‖ ≤ A * Real.exp (B * ‖w‖ ^ (3 / 4 : ℝ)) := by
  set A₀ := |C| * Real.exp (b ^ 2 / 2 + 3 * (|a| + 3 / 2) ^ 2) * Real.sqrt Real.pi
  have hA₀ : 0 ≤ A₀ := by positivity
  refine ⟨A₀ * Real.exp 12, 24, fun w => ?_⟩
  set r := w ^ (2⁻¹ : ℂ)
  have hr : ‖r‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    have := Complex.norm_cpow_real w (2⁻¹ : ℝ)
    simp only [r]; push_cast at this ⊢; rw [this]; norm_num
  have hy : |r.im| ≤ ‖w‖ ^ (1 / 2 : ℝ) := hr ▸ Complex.abs_im_le_norm r
  have hk := log_growth_le (norm_nonneg w) (abs_nonneg r.im) hy
  calc ‖cosSquare f w‖ = ‖cosTransform f r‖ := rfl
    _ ≤ A₀ * Real.exp (6 * |r.im| * Real.log (|r.im| + 2)) := cosTransform_bound hdecay r
    _ ≤ A₀ * Real.exp (12 + 24 * ‖w‖ ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA₀
    _ = A₀ * Real.exp 12 * Real.exp (24 * ‖w‖ ^ (3 / 4 : ℝ)) := by rw [Real.exp_add]; ring

/-! ## §4 — a nonzero profile has a nonzero transform -/

open FourierTransform in
theorem cosTransform_ne_zero {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) : ∃ z : ℂ, cosTransform f z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℂ := fun v => (f v : ℂ)
  have hgc : Continuous g := continuous_ofReal.comp hf
  have hfi : Integrable f := by
    have h0 := (dominated_of_decay hf hdecay).2 0
    simp only [zero_mul, Real.exp_zero, one_mul] at h0
    exact (integrable_norm_iff hf.aestronglyMeasurable).mp (by simpa [Real.norm_eq_abs] using h0)
  have hgi : Integrable g := hfi.ofReal
  have hexp : ∀ x : ℝ, ‖Complex.exp (↑x * I)‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I x
  have hint : ∀ c : ℝ, Integrable (fun v : ℝ => Complex.exp (↑(c * v) * I) * g v) := by
    intro c
    refine hgi.norm.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, hexp, one_mul]
  have hF : ∀ ξ : ℝ, 𝓕 g ξ = 0 := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    set c := 2 * Real.pi * ξ
    have e1 : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • g v) =
        ∫ v : ℝ, Complex.exp (↑(-c * v) * I) * g v := by
      congr 1; funext v; rw [smul_eq_mul]; congr 3; simp only [c]; ring_nf
    have e2 : (∫ v : ℝ, Complex.exp (↑(-c * v) * I) * g v) =
        ∫ v : ℝ, Complex.exp (↑(c * v) * I) * g v := by
      rw [← integral_neg_eq_self]
      congr 1; funext v
      simp only [g, heven]; congr 3; ring_nf
    have e3 : (∫ v : ℝ, Complex.exp (↑(-c * v) * I) * g v) +
        ∫ v : ℝ, Complex.exp (↑(c * v) * I) * g v = 2 * cosTransform f c := by
      rw [← integral_add (hint _) (hint _)]
      simp only [cosTransform]
      refine Eq.trans ?_ (integral_const_mul (μ := volume) (2 : ℂ)
        (fun v : ℝ => (f v : ℂ) * Complex.cos (↑c * ↑v)))
      congr 1; funext v
      simp only [g, Complex.cos]
      push_cast
      ring_nf
    rw [e1]
    have h2 : 2 * (∫ v : ℝ, Complex.exp (↑(-c * v) * I) * g v) = 0 := by
      rw [two_mul]; nth_rewrite 2 [e2]; rw [e3, hcon]; ring
    simpa using h2
  have hF0 : 𝓕 g = 0 := funext hF
  have hinv := Continuous.fourierInv_fourier_eq hgc hgi (by rw [hF0]; exact integrable_zero _ _ _)
  rw [hF0] at hinv
  obtain ⟨v, hv⟩ := hfne
  have h0 : (𝓕⁻ (0 : ℝ → ℂ)) v = 0 := by
    simp [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  have := congrFun hinv v
  rw [h0] at this
  simp only [g] at this
  exact hv (by exact_mod_cast this.symm)

/-! ## §5 — the product -/

/-- **The cosine transform of an even, continuous, nonzero profile with the kernel's decay is a
product over the squares of its zeros.** -/
theorem cosTransform_is_a_product {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) :
    Summable (fun i : zeroIndex (cosSquare f) => ‖i.point‖⁻¹) ∧
    HasProdLocallyUniformlyOn (fun (i : zeroIndex (cosSquare f)) (z : ℂ) => 1 - z ^ 2 / i.point)
      (fun z => ∏' i : zeroIndex (cosSquare f), (1 - z ^ 2 / i.point)) Set.univ ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      ∫ v : ℝ, (f v : ℂ) * Complex.cos (z * v) = c * z ^ (2 * analyticOrderNatAt (cosSquare f) 0) *
        ∏' i : zeroIndex (cosSquare f), (1 - z ^ 2 / i.point) := by
  obtain ⟨A, B, hgr⟩ := cosSquare_growth hdecay
  have hne : ∃ w, cosSquare f w ≠ 0 := by
    obtain ⟨z, hz⟩ := cosTransform_ne_zero hf heven hdecay hfne
    exact ⟨z ^ 2, by rw [cosSquare_sq]; exact hz⟩
  obtain ⟨hs, hp, c, hc, hfac⟩ := entire_of_order_lt_one_is_a_product
    (cosSquare_differentiable (dominated_of_decay hf hdecay)) hne (by norm_num : (3 / 4 : ℝ) < 1) hgr
  refine ⟨hs, ?_, c, hc, fun z => ?_⟩
  · exact hp.comp (fun z : ℂ => z ^ 2) (t := Set.univ) (mapsTo_univ _ _)
      (continuous_pow 2).continuousOn
  · show cosTransform f z = _
    rw [← cosSquare_sq, hfac, pow_mul]

/-! ## §6 — the heat family -/

/-- The heat profile `e^{t v²} · endsClearedKernel v`. -/
noncomputable def heatProfileFn (t : ℝ) (v : ℝ) : ℝ := Real.exp (t * v ^ 2) * endsClearedKernel v

theorem heatProfileFn_continuous (t : ℝ) : Continuous (heatProfileFn t) :=
  (by fun_prop : Continuous fun v : ℝ => Real.exp (t * v ^ 2)).mul endsClearedKernel_continuous

theorem heatProfileFn_even (t v : ℝ) : heatProfileFn t (-v) = heatProfileFn t v := by
  simp only [heatProfileFn, neg_sq, endsClearedKernel_even]

theorem endsClearedKernel_ne_zero : ∃ v, endsClearedKernel v ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := RET.Convergence.TheTotalIsTheHeatFlowsLimit.heatFamily_zero_at_the_ends
  simp [heatFamily, h] at h1

theorem heatProfileFn_ne_zero (t : ℝ) : ∃ v, heatProfileFn t v ≠ 0 := by
  obtain ⟨v, hv⟩ := endsClearedKernel_ne_zero
  exact ⟨v, mul_ne_zero (Real.exp_pos _).ne' hv⟩

/-- **No member of the heat family vanishes identically.** -/
theorem heatFamily_ne_zero (t : ℝ) : ∃ z : ℂ, heatFamily t z ≠ 0 :=
  cosTransform_ne_zero (heatProfileFn_continuous t) (heatProfileFn_even t) (heatProfile_decay t)
    (heatProfileFn_ne_zero t)

/-- The heat family as a function of `w = z²`: `heatFamily t` at the principal square root of `w`. -/
noncomputable def heatSquare (t : ℝ) (w : ℂ) : ℂ := heatFamily t (w ^ (2⁻¹ : ℂ))

theorem heatSquare_eq_cosSquare (t : ℝ) : heatSquare t = cosSquare (heatProfileFn t) := rfl

theorem heatSquare_sq (t : ℝ) (z : ℂ) : heatSquare t (z ^ 2) = heatFamily t z :=
  cosSquare_sq (heatProfileFn t) z

theorem heatSquare_differentiable (t : ℝ) : Differentiable ℂ (heatSquare t) :=
  cosSquare_differentiable (dominated_of_decay (heatProfileFn_continuous t) (heatProfile_decay t))

theorem heatSquare_growth (t : ℝ) :
    ∃ A B : ℝ, ∀ w : ℂ, ‖heatSquare t w‖ ≤ A * Real.exp (B * ‖w‖ ^ (3 / 4 : ℝ)) :=
  cosSquare_growth (heatProfile_decay t)

/-- The zeros of `heatSquare t` are exactly the squares of the zeros of `heatFamily t`. -/
theorem heatSquare_eq_zero_iff (t : ℝ) (w : ℂ) :
    heatSquare t w = 0 ↔ ∃ z : ℂ, z ^ 2 = w ∧ heatFamily t z = 0 :=
  ⟨fun h => ⟨w ^ (2⁻¹ : ℂ), cpow_half_sq w, h⟩,
    fun ⟨z, hz, h⟩ => by rw [← hz, heatSquare_sq]; exact h⟩

theorem heatSquare_ne_zero (t : ℝ) : ∃ w : ℂ, heatSquare t w ≠ 0 := by
  obtain ⟨z, hz⟩ := heatFamily_ne_zero t
  exact ⟨z ^ 2, by rw [heatSquare_sq]; exact hz⟩

/-- **Every member of the heat family is a product over the squares of its zeros.** -/
theorem heatFamily_is_a_product (t : ℝ) :
    Summable (fun i : zeroIndex (heatSquare t) => ‖i.point‖⁻¹) ∧
    HasProdLocallyUniformlyOn (fun (i : zeroIndex (heatSquare t)) (z : ℂ) => 1 - z ^ 2 / i.point)
      (fun z => ∏' i : zeroIndex (heatSquare t), (1 - z ^ 2 / i.point)) Set.univ ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      heatFamily t z = c * z ^ (2 * analyticOrderNatAt (heatSquare t) 0) *
        ∏' i : zeroIndex (heatSquare t), (1 - z ^ 2 / i.point) :=
  cosTransform_is_a_product (heatProfileFn_continuous t) (heatProfileFn_even t)
    (heatProfile_decay t) (heatProfileFn_ne_zero t)

/-- **Capstone — the heat family is a product.** For every real `t`: `heatFamily t` is not
identically zero; `heatSquare t` reads it in `w = z²`, is entire, and grows at most like
`e^{B ‖w‖^{3/4}}`; and `heatFamily t z = c · z^{2m} · ∏ₖ (1 − z²/wₖ)` with `c ≠ 0`, `m` the order of
`heatSquare t` at `0`, and `wₖ` the nonzero zeros of `heatSquare t` by multiplicity, with `∑ₖ 1/|wₖ| < ∞` and the product converging locally uniformly. -/
theorem the_heat_family_is_a_product :
    (∀ t : ℝ, ∃ z : ℂ, heatFamily t z ≠ 0) ∧
    (∀ (t : ℝ) (z : ℂ), heatSquare t (z ^ 2) = heatFamily t z) ∧
    (∀ t : ℝ, Differentiable ℂ (heatSquare t)) ∧
    (∀ t : ℝ, ∃ A B : ℝ, ∀ w : ℂ, ‖heatSquare t w‖ ≤ A * Real.exp (B * ‖w‖ ^ (3 / 4 : ℝ))) ∧
    ∀ t : ℝ,
      Summable (fun i : zeroIndex (heatSquare t) => ‖i.point‖⁻¹) ∧
      HasProdLocallyUniformlyOn (fun (i : zeroIndex (heatSquare t)) (z : ℂ) => 1 - z ^ 2 / i.point)
        (fun z => ∏' i : zeroIndex (heatSquare t), (1 - z ^ 2 / i.point)) Set.univ ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
        heatFamily t z = c * z ^ (2 * analyticOrderNatAt (heatSquare t) 0) *
          ∏' i : zeroIndex (heatSquare t), (1 - z ^ 2 / i.point) :=
  ⟨heatFamily_ne_zero, heatSquare_sq, heatSquare_differentiable, heatSquare_growth,
    heatFamily_is_a_product⟩

/-! ## Axiom footprint -/

#print axioms dominated_of_decay
#print axioms cosTransform_differentiable
#print axioms cosSquare_of_sq
#print axioms cosSquare_sq
#print axioms cosSquare_conj
#print axioms cosSquare_differentiable
#print axioms log_growth_le
#print axioms cosSquare_growth
#print axioms cosTransform_ne_zero
#print axioms cosTransform_is_a_product
#print axioms endsClearedKernel_ne_zero
#print axioms heatFamily_ne_zero
#print axioms heatSquare_sq
#print axioms heatSquare_differentiable
#print axioms heatSquare_growth
#print axioms heatSquare_eq_zero_iff
#print axioms heatSquare_ne_zero
#print axioms heatFamily_is_a_product
#print axioms the_heat_family_is_a_product

end RET.Convergence.TheHeatFamilyIsAProduct
