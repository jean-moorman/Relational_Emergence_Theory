/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStripShrinks — de Bruijn's strip lemma for cosine transforms: for `f` continuous, even, nonzero,
  with the kernel's decay, and `s > 0`, if every zero of `F = cosTransform f` lies in `|Im z| ≤ Δ`, every zero of `z ↦ F(z + is) + F(z − is)` lies in
  `|Im z| ≤ √(max (Δ² − s²) 0)`, and that pair is the transform of `2 cosh(s v) · f v`

## §1 — conjugate zeros have equal multiplicity

For an entire `G` with `G(w̄) = conj G(w)`, near `u` write `G = (w − u)ⁿ g` with `g u ≠ 0`; then near
`ū`, `G = (w − ū)ⁿ · conj ∘ g ∘ conj`, and `conj ∘ g ∘ conj` is holomorphic there. So the order of `G`
at `ū` equals its order at `u`, finite or infinite (`analyticOrderNatAt_conj`).

## §2 — the shift pair is the `cosh`-weighted transform

For a dominated profile every `f v · cos(w v)` is integrable (`cosTransform_integrable`), and
`cos((z + is)v) + cos((z − is)v) = 2 cos(z v) cosh(s v)`, so

  > `F(z + is) + F(z − is) = cosTransform (v ↦ 2 cosh(s v) · f v) z` (`cosTransform_shift_add`).

For real `f`, `F(z̄) = conj F(z)` (`cosTransform_conj`).

## §3 — under `Im z > 0`, a conjugate pair of zeros is farther, in product, from `z + is` than
  from `z − is`

With `ρ = α + iβ`, `U = (Re z − α)²`, `A = Im z + s`, `B = Im z − s`:
`(U + (A − β)²)(U + (A + β)²) − (U + (B − β)²)(U + (B + β)²) = 8 (Im z) s (U + (Im z)² + s² − β²)`,
positive when `Im z > 0`, `s > 0`, `β² < (Im z)² + s²` (`pair_lt`). The factor
`(1 − ζ²/ρ²) · conj(1 − ζ̄²/ρ²)` has norm `‖ζ − ρ‖‖ζ − ρ̄‖ · ‖ζ + ρ‖‖ζ + ρ̄‖ / ‖ρ‖⁴` (`factor_norm`), so
it is strictly larger in norm at `z + is` than at `z − is` (`factor_lt`).

## §4 — the strip shrinks

By `cosTransform_is_a_product`, `F ζ = c ζ^{2m} P ζ` with `P` the product over the nonzero zeros `wₖ`
of `cosSquare f`; each `wₖ = ρₖ²` with `F ρₖ = 0`, so `|Im ρₖ| ≤ Δ`. For real `f`,
`‖F ζ‖² = ‖c‖² ‖ζ‖^{4m} · ‖P ζ‖ ‖P ζ̄‖`, and `‖P ζ‖ ‖P ζ̄‖` is the limit of the finite products of the
paired factors of §3 (`tendsto_paired`). For `Im z > √(max (Δ² − s²) 0)`, `F(z + is) ≠ 0`, and
comparing these products (with one factor, or `ζ^{2m}`, strict) shows `‖F(z + is)‖ ≠ ‖F(z − is)‖`,
so the pair cannot cancel; with no zeros and `m = 0`, `F` is the constant `c ≠ 0` and the pair is
`2c ≠ 0`. `Im z < −√(…)` follows by evenness (`the_strip_shrinks`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHeatFamilyIsAProduct
import Mathlib

namespace RET.Convergence.TheStripShrinks

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open RET.Convergence.TheHeatFamilyOfTheTotal (Dominated norm_cos_le im_mul_ofReal_abs)
open RET.Convergence.TheHeatFamilyIsAProduct (cosTransform)

/-! ## §1 — conjugate zeros have equal multiplicity -/

theorem conj_tendsto (u : ℂ) : Tendsto (starRingEnd ℂ) (𝓝 (conj u)) (𝓝 u) := by
  simpa using (Complex.continuous_conj.tendsto (conj u))

theorem analyticOrderAt_conj_of_natCast {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hconj : ∀ w, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) {u : ℂ} {n : ℕ}
    (hn : analyticOrderAt G u = n) : analyticOrderAt G (conj u) = n := by
  obtain ⟨g, hg, hgu, hev⟩ := ((hG.analyticAt u).analyticOrderAt_eq_natCast).mp hn
  rw [(hG.analyticAt _).analyticOrderAt_eq_natCast]
  have hGc : ∀ w, G w = conj (G (conj w)) := fun w => by rw [← hconj, conj_conj]
  refine ⟨fun w => conj (g (conj w)), ?_, by simpa using hgu, ?_⟩
  · have hd : ∀ᶠ x in 𝓝 u, DifferentiableAt ℂ g x :=
      hg.eventually_analyticAt.mono fun x hx => hx.differentiableAt
    have hd' : ∀ᶠ w in 𝓝 (conj u), DifferentiableAt ℂ (fun w => conj (g (conj w))) w := by
      filter_upwards [(conj_tendsto u).eventually hd] with w hw
      have := hw.conj_conj
      simpa [Function.comp_def] using this
    exact DifferentiableOn.analyticAt (s := {w | DifferentiableAt ℂ (fun w => conj (g (conj w))) w})
      (fun w hw => hw.differentiableWithinAt) hd'
  · filter_upwards [(conj_tendsto u).eventually hev] with w hw
    rw [hGc w, hw]
    simp [map_mul, map_pow, map_sub]

theorem analyticOrderAt_conj_of_top {G : ℂ → ℂ}
    (hconj : ∀ w, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) {u : ℂ}
    (hn : analyticOrderAt G u = ⊤) : analyticOrderAt G (conj u) = ⊤ := by
  rw [analyticOrderAt_eq_top] at hn ⊢
  filter_upwards [(conj_tendsto u).eventually hn] with w hw
  have := hconj (conj w)
  rw [conj_conj, hw, map_zero] at this
  exact this

/-- **Conjugate zeros have equal multiplicity**: an entire function commuting with conjugation has
the same order at `conj u` as at `u`. -/
theorem analyticOrderNatAt_conj {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hconj : ∀ w, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) (u : ℂ) :
    analyticOrderNatAt G (starRingEnd ℂ u) = analyticOrderNatAt G u := by
  unfold analyticOrderNatAt
  cases h : analyticOrderAt G u with
  | top => rw [analyticOrderAt_conj_of_top hconj h]
  | coe n => rw [analyticOrderAt_conj_of_natCast hG hconj h]

/-! ## §2 — the shift pair is the `cosh`-weighted transform -/

theorem cosTransform_integrable {f : ℝ → ℝ} (hd : Dominated f) (w : ℂ) :
    Integrable (fun v : ℝ => (f v : ℂ) * Complex.cos (w * v)) := by
  have hc := hd.1
  refine (hd.2 |w.im|).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have := norm_cos_le (w * v)
  rw [im_mul_ofReal_abs] at this
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- **The shift pair is the `cosh`-weighted transform**: `F(z + is) + F(z − is)` is the cosine
transform of `2 cosh(s v) · f v`. -/
theorem cosTransform_shift_add {f : ℝ → ℝ} (hd : Dominated f) (s : ℝ) (z : ℂ) :
    cosTransform f (z + s * I) + cosTransform f (z - s * I) =
      cosTransform (fun v => 2 * Real.cosh (s * v) * f v) z := by
  unfold cosTransform
  rw [← integral_add (cosTransform_integrable hd _) (cosTransform_integrable hd _)]
  congr 1; funext v
  rw [show (z + s * I) * v = z * v + (s * v : ℝ) * I by push_cast; ring,
    show (z - s * I) * v = z * v - (s * v : ℝ) * I by push_cast; ring,
    Complex.cos_add, Complex.cos_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  push_cast
  ring

theorem cosTransform_conj (f : ℝ → ℝ) (z : ℂ) :
    cosTransform f (conj z) = conj (cosTransform f z) := by
  unfold cosTransform
  refine Eq.trans ?_ integral_conj
  congr 1; funext v
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

/-! ## §3 — under `Im z > 0`, a conjugate pair of zeros is farther, in product, from `z + is` than
  from `z − is` -/

theorem sq_norm_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- **The pair inequality.** For `Im z > 0`, `s > 0` and `(Im ρ)² < (Im z)² + s²`, the conjugate pair
`ρ, ρ̄` is strictly farther, in product, from `z + is` than from `z − is`. -/
theorem pair_lt {ρ z : ℂ} {s : ℝ} (hs : 0 < s) (hy : 0 < z.im)
    (hβ : ρ.im ^ 2 < z.im ^ 2 + s ^ 2) :
    ‖z - s * I - ρ‖ * ‖z - s * I - conj ρ‖ < ‖z + s * I - ρ‖ * ‖z + s * I - conj ρ‖ := by
  set U := (z.re - ρ.re) ^ 2
  have e1 : ‖z + s * I - ρ‖ ^ 2 = U + (z.im + s - ρ.im) ^ 2 := by rw [sq_norm_eq]; simp [U]
  have e2 : ‖z + s * I - conj ρ‖ ^ 2 = U + (z.im + s + ρ.im) ^ 2 := by
    rw [sq_norm_eq]; simp [U]
  have e3 : ‖z - s * I - ρ‖ ^ 2 = U + (z.im - s - ρ.im) ^ 2 := by rw [sq_norm_eq]; simp [U]
  have e4 : ‖z - s * I - conj ρ‖ ^ 2 = U + (z.im - s + ρ.im) ^ 2 := by
    rw [sq_norm_eq]; simp [U]
  have hU : 0 ≤ U := sq_nonneg _
  have hid : (U + (z.im + s - ρ.im) ^ 2) * (U + (z.im + s + ρ.im) ^ 2) -
      (U + (z.im - s - ρ.im) ^ 2) * (U + (z.im - s + ρ.im) ^ 2) =
      8 * z.im * s * (U + z.im ^ 2 + s ^ 2 - ρ.im ^ 2) := by ring
  have hpos : 0 < 8 * z.im * s * (U + z.im ^ 2 + s ^ 2 - ρ.im ^ 2) := by
    have : 0 < U + z.im ^ 2 + s ^ 2 - ρ.im ^ 2 := by linarith
    positivity
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, e1, e2, e3, e4]
  linarith

/-- The factor of `w = ρ²` paired with its conjugate reading. -/
theorem factor_norm {ρ ζ : ℂ} (hρ : ρ ≠ 0) :
    ‖(1 - ζ ^ 2 / ρ ^ 2) * conj (1 - conj ζ ^ 2 / ρ ^ 2)‖ =
      (‖ζ - ρ‖ * ‖ζ - conj ρ‖) * (‖ζ - -ρ‖ * ‖ζ - conj (-ρ)‖) / ‖ρ‖ ^ 4 := by
  have hρ' : conj ρ ≠ 0 := (map_ne_zero _).mpr hρ
  have h1 : 1 - ζ ^ 2 / ρ ^ 2 = -((ζ - ρ) * (ζ - -ρ)) / ρ ^ 2 := by field_simp; ring
  have h2 : conj (1 - conj ζ ^ 2 / ρ ^ 2) = -((ζ - conj ρ) * (ζ - conj (-ρ))) / conj ρ ^ 2 := by
    simp only [map_sub, map_one, map_div₀, map_pow, conj_conj, map_neg]
    field_simp; ring
  rw [h1, h2, norm_mul, norm_div, norm_div, norm_neg, norm_neg, norm_mul, norm_mul, norm_pow,
    norm_pow, Complex.norm_conj]
  have : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  field_simp

theorem factor_lt {ρ z : ℂ} {s : ℝ} (hρ : ρ ≠ 0) (hs : 0 < s) (hy : 0 < z.im)
    (hβ : ρ.im ^ 2 < z.im ^ 2 + s ^ 2) :
    ‖(1 - (z - s * I) ^ 2 / ρ ^ 2) * conj (1 - conj (z - s * I) ^ 2 / ρ ^ 2)‖ <
      ‖(1 - (z + s * I) ^ 2 / ρ ^ 2) * conj (1 - conj (z + s * I) ^ 2 / ρ ^ 2)‖ := by
  rw [factor_norm hρ, factor_norm hρ]
  have h4 : 0 < ‖ρ‖ ^ 4 := by have := norm_pos_iff.mpr hρ; positivity
  apply div_lt_div_of_pos_right _ h4
  exact mul_lt_mul'' (pair_lt hs hy hβ) (pair_lt hs hy (by simpa using hβ))
    (by positivity) (by positivity)

/-! ## §4 — the strip shrinks -/

open RET.Convergence.TheHeatFamilyIsAProduct (cosSquare cosTransform_is_a_product cosTransform_even
  cpow_half_sq)
open RET.Convergence.EntireOfOrderLessThanOneIsAProduct (zeroIndex zeroIndex.point
  zeroIndex.point_ne_zero)

/-- The product over the zeros, at `ζ` times the conjugate of its value at `ζ̄`, is the limit of the
finite products of the paired factors. -/
theorem tendsto_paired {ι : Type*} {g : ι → ℂ → ℂ} {P : ℂ → ℂ}
    (hp : HasProdLocallyUniformlyOn g P Set.univ) (ζ : ℂ) :
    Tendsto (fun S : Finset ι => ∏ i ∈ S, ‖g i ζ * conj (g i (conj ζ))‖) atTop
      (𝓝 (‖P ζ‖ * ‖P (conj ζ)‖)) := by
  have h1 : Tendsto (fun S : Finset ι => ∏ i ∈ S, g i ζ) atTop (𝓝 (P ζ)) :=
    hp.hasProd (mem_univ ζ)
  have h2 : Tendsto (fun S : Finset ι => ∏ i ∈ S, g i (conj ζ)) atTop (𝓝 (P (conj ζ))) :=
    hp.hasProd (mem_univ (conj ζ))
  refine (h1.norm.mul h2.norm).congr fun S => ?_
  simp only [norm_mul, Complex.norm_conj, Finset.prod_mul_distrib, norm_prod]

/-- **The strip shrinks** (de Bruijn): if every zero of the cosine transform of `f` lies in
`|Im z| ≤ Δ`, then for `s > 0` every zero of `z ↦ F(z + is) + F(z − is)` lies in
`|Im z| ≤ √(max (Δ² − s²) 0)`. -/
theorem the_strip_shrinks {f : ℝ → ℝ} {C a b : ℝ} (hf : Continuous f)
    (heven : ∀ v, f (-v) = f v)
    (hdecay : ∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4))
    (hfne : ∃ v, f v ≠ 0) {Δ s : ℝ} (hΔ : 0 ≤ Δ) (hs : 0 < s)
    (hzeros : ∀ z : ℂ, cosTransform f z = 0 → |z.im| ≤ Δ) (z : ℂ)
    (hz : cosTransform f (z + s * I) + cosTransform f (z - s * I) = 0) :
    |z.im| ≤ Real.sqrt (max (Δ ^ 2 - s ^ 2) 0) := by
  classical
  set Y := Real.sqrt (max (Δ ^ 2 - s ^ 2) 0)
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hYsq : Y ^ 2 = max (Δ ^ 2 - s ^ 2) 0 := Real.sq_sqrt (le_max_right _ _)
  obtain ⟨-, hp, c, hc, hfac⟩ := cosTransform_is_a_product hf heven hdecay hfne
  set m := analyticOrderNatAt (cosSquare f) 0
  set P : ℂ → ℂ := fun ζ => ∏' i : zeroIndex (cosSquare f), (1 - ζ ^ 2 / i.point)
  have hF : ∀ ζ, cosTransform f ζ = c * ζ ^ (2 * m) * P ζ := hfac
  -- every zero of the product sits in the strip
  have hroot : ∀ i : zeroIndex (cosSquare f),
      (i.point ^ (2⁻¹ : ℂ)) ^ 2 = i.point ∧ i.point ^ (2⁻¹ : ℂ) ≠ 0 ∧
        |(i.point ^ (2⁻¹ : ℂ)).im| ≤ Δ := by
    intro i
    have hsq := cpow_half_sq i.point
    refine ⟨hsq, fun h0 => i.point_ne_zero (by rw [← hsq, h0]; ring), hzeros _ ?_⟩
    have hord : analyticOrderNatAt (cosSquare f) i.point ≠ 0 := by
      have := i.2.2; simp only [zeroIndex.point] at this ⊢; omega
    have h0 : cosSquare f i.point = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord
    exact h0
  -- the main claim, for a point above the strip
  have main : ∀ z : ℂ, Y < z.im →
      cosTransform f (z + s * I) + cosTransform f (z - s * I) ≠ 0 := by
    intro z hyY hsum
    have hy : 0 < z.im := lt_of_le_of_lt hY0 hyY
    have hy2 : Δ ^ 2 < z.im ^ 2 + s ^ 2 := by
      have : Y ^ 2 < z.im ^ 2 := pow_lt_pow_left₀ hyY hY0 two_ne_zero
      rw [hYsq] at this
      have := le_max_left (Δ ^ 2 - s ^ 2) 0
      linarith
    set ζp := z + s * I
    set ζm := z - s * I
    have hFp : cosTransform f ζp ≠ 0 := by
      intro h0
      have h1 := hzeros _ h0
      have him : ζp.im = z.im + s := by simp [ζp]
      rw [him, abs_of_pos (by linarith)] at h1
      nlinarith [mul_pos hy hs]
    have hFm : cosTransform f ζm ≠ 0 := by
      intro h0; rw [h0, add_zero] at hsum; exact hFp hsum
    have hnorm : ‖cosTransform f ζp‖ = ‖cosTransform f ζm‖ := by
      rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
    -- `‖F ζ‖² = ‖c‖² ‖ζ‖^{4m} Φ ζ`
    set Φ : ℂ → ℝ := fun ζ => ‖P ζ‖ * ‖P (conj ζ)‖
    have hsq : ∀ ζ, ‖cosTransform f ζ‖ ^ 2 = ‖c‖ ^ 2 * ‖ζ‖ ^ (4 * m) * Φ ζ := by
      intro ζ
      have h1 : ‖cosTransform f ζ‖ ^ 2 = ‖cosTransform f ζ‖ * ‖cosTransform f (conj ζ)‖ := by
        rw [cosTransform_conj, Complex.norm_conj, sq]
      rw [h1, hF ζ, hF (conj ζ)]
      simp only [norm_mul, norm_pow, Complex.norm_conj, Φ]
      ring
    have hΦnn : ∀ ζ, 0 ≤ Φ ζ := fun ζ => by positivity
    have hzn : ‖ζm‖ < ‖ζp‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      rw [sq_norm_eq, sq_norm_eq]
      simp only [ζp, ζm, add_re, sub_re, add_im, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im]
      nlinarith [mul_pos hy hs]
    -- the paired factors
    set h : zeroIndex (cosSquare f) → ℂ → ℂ := fun i ζ =>
      (1 - ζ ^ 2 / i.point) * conj (1 - conj ζ ^ 2 / i.point)
    have hlt : ∀ i, ‖h i ζm‖ < ‖h i ζp‖ := by
      intro i
      obtain ⟨hsq, hne, him⟩ := hroot i
      have hβ : (i.point ^ (2⁻¹ : ℂ)).im ^ 2 < z.im ^ 2 + s ^ 2 := by
        have : (i.point ^ (2⁻¹ : ℂ)).im ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
        linarith
      have := factor_lt hne hs hy hβ
      simp only [hsq] at this
      exact this
    have hlimp := tendsto_paired hp ζp
    have hlimm := tendsto_paired hp ζm
    have hΦle : Φ ζm ≤ Φ ζp :=
      le_of_tendsto_of_tendsto' hlimm hlimp fun S =>
        Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => (hlt i).le)
    have hpos : 0 < ‖c‖ ^ 2 * ‖ζm‖ ^ (4 * m) * Φ ζm := by
      rw [← hsq]; exact pow_pos (norm_pos_iff.mpr hFm) 2
    have hΦm : 0 < Φ ζm := by
      rcases (hΦnn ζm).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
      · exact h0
    have heq : ‖c‖ ^ 2 * ‖ζp‖ ^ (4 * m) * Φ ζp = ‖c‖ ^ 2 * ‖ζm‖ ^ (4 * m) * Φ ζm := by
      rw [← hsq, ← hsq, hnorm]
    have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
    rcases Nat.eq_zero_or_pos m with hm | hm
    · -- `m = 0`
      rw [hm, mul_zero, pow_zero, pow_zero, mul_one] at heq
      have hΦeq : Φ ζp = Φ ζm := mul_left_cancel₀ hc2.ne' heq
      by_cases hemp : IsEmpty (zeroIndex (cosSquare f))
      · have hP1 : ∀ ζ, P ζ = 1 := fun ζ => tprod_empty
        have h1 := hF ζp
        have h2 := hF ζm
        rw [hP1, hm, mul_zero, pow_zero, mul_one, mul_one] at h1 h2
        rw [h1, h2] at hsum
        exact hc (by linear_combination hsum / 2)
      · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hemp
        set A := ‖h i₀ ζp‖
        set B := ‖h i₀ ζm‖
        have hAB : B < A := hlt i₀
        have hB0 : 0 ≤ B := norm_nonneg _
        have hev : ∀ᶠ S in (atTop : Filter (Finset (zeroIndex (cosSquare f)))),
            A * ∏ i ∈ S, ‖h i ζm‖ ≤ B * ∏ i ∈ S, ‖h i ζp‖ := by
          filter_upwards [eventually_ge_atTop {i₀}] with S hS
          have hi : i₀ ∈ S := hS (Finset.mem_singleton_self i₀)
          rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
          have hle : ∏ i ∈ S.erase i₀, ‖h i ζm‖ ≤ ∏ i ∈ S.erase i₀, ‖h i ζp‖ :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => (hlt i).le)
          have hnn : 0 ≤ ∏ i ∈ S.erase i₀, ‖h i ζm‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
          calc A * (B * ∏ i ∈ S.erase i₀, ‖h i ζm‖) = B * (A * ∏ i ∈ S.erase i₀, ‖h i ζm‖) := by
                ring
            _ ≤ B * (A * ∏ i ∈ S.erase i₀, ‖h i ζp‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hle (hB0.trans hAB.le)) hB0
        have hlim := le_of_tendsto_of_tendsto (hlimm.const_mul A) (hlimp.const_mul B) hev
        change A * Φ ζm ≤ B * Φ ζp at hlim
        rw [hΦeq] at hlim
        nlinarith
    · -- `m ≥ 1`
      have hpow : ‖ζm‖ ^ (4 * m) < ‖ζp‖ ^ (4 * m) :=
        pow_lt_pow_left₀ hzn (norm_nonneg _) (by omega)
      have : ‖c‖ ^ 2 * ‖ζm‖ ^ (4 * m) * Φ ζm < ‖c‖ ^ 2 * ‖ζp‖ ^ (4 * m) * Φ ζp := by
        calc ‖c‖ ^ 2 * ‖ζm‖ ^ (4 * m) * Φ ζm < ‖c‖ ^ 2 * ‖ζp‖ ^ (4 * m) * Φ ζm := by gcongr
          _ ≤ ‖c‖ ^ 2 * ‖ζp‖ ^ (4 * m) * Φ ζp := by gcongr
      linarith
  -- both half-planes, by evenness
  by_contra hcon
  push Not at hcon
  rcases lt_abs.mp hcon with h | h
  · exact main z h hz
  · apply main (-z) (by simpa using h)
    rw [show -z + s * I = -(z - s * I) by ring, show -z - s * I = -(z + s * I) by ring,
      cosTransform_even, cosTransform_even, add_comm]
    exact hz

/-- **Capstone — the strip shrinks under the `cosh` weight.** Conjugate zeros of a real entire
function have equal multiplicity; the shift pair of a dominated profile's transform is the transform of
`2 cosh(s v) · f v`; and for `f` continuous, even, nonzero, with the kernel's decay, if `0 ≤ Δ` and
every zero of its transform lies in `|Im z| ≤ Δ` then for `s > 0` every zero of the shift pair lies in
`|Im z| ≤ √(max (Δ² − s²) 0)`. -/
theorem the_strip_shrinks_under_the_cosh_weight :
    (∀ (G : ℂ → ℂ), Differentiable ℂ G →
      (∀ w, G (starRingEnd ℂ w) = starRingEnd ℂ (G w)) →
      ∀ u, analyticOrderNatAt G (starRingEnd ℂ u) = analyticOrderNatAt G u) ∧
    (∀ (f : ℝ → ℝ), Dominated f → ∀ (s : ℝ) (z : ℂ),
      cosTransform f (z + s * I) + cosTransform f (z - s * I) =
        cosTransform (fun v => 2 * Real.cosh (s * v) * f v) z) ∧
    (∀ (f : ℝ → ℝ) (C a b : ℝ), Continuous f → (∀ v, f (-v) = f v) →
      (∀ v, |f v| ≤ C * Real.exp (a * v ^ 2 + b * |v| - Real.exp (2 * |v|) / 4)) →
      (∃ v, f v ≠ 0) → ∀ (Δ s : ℝ), 0 ≤ Δ → 0 < s →
      (∀ z : ℂ, cosTransform f z = 0 → |z.im| ≤ Δ) → ∀ z : ℂ,
      cosTransform f (z + s * I) + cosTransform f (z - s * I) = 0 →
      |z.im| ≤ Real.sqrt (max (Δ ^ 2 - s ^ 2) 0)) :=
  ⟨fun _ hG hconj u => analyticOrderNatAt_conj hG hconj u,
    fun _ hd s z => cosTransform_shift_add hd s z,
    fun _ _ _ _ hf heven hdecay hfne _ _ hΔ hs hzeros z hz =>
      the_strip_shrinks hf heven hdecay hfne hΔ hs hzeros z hz⟩

/-! ## Axiom footprint -/

#print axioms analyticOrderNatAt_conj
#print axioms cosTransform_integrable
#print axioms cosTransform_shift_add
#print axioms cosTransform_conj
#print axioms pair_lt
#print axioms factor_norm
#print axioms factor_lt
#print axioms tendsto_paired
#print axioms the_strip_shrinks
#print axioms the_strip_shrinks_under_the_cosh_weight

end RET.Convergence.TheStripShrinks
