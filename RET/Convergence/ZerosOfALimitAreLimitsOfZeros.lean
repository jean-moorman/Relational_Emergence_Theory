/-
Copyright (c) 2026 RET program. GPL-3.0.

# ZerosOfALimitAreLimitsOfZeros — a zero of a locally uniform limit of holomorphic functions,
  not locally identically zero, is approached by zeros of the approximants

## §1 — an isolated zero sits inside a circle on which the limit is bounded away from zero

Let `f` be holomorphic on an open `U ∋ z₀` with `f z₀ = 0` and `f` not identically zero near `z₀`.
By the isolated-zeros principle `f ≠ 0` on a punctured neighbourhood of `z₀`, so for every `ε > 0`
there is `0 < r < ε` with `closedBall z₀ r ⊆ U` and `f ≠ 0` on `sphere z₀ r`
(`isolated_zero_circle`). On the compact sphere `‖f‖` attains a positive minimum `m`
(`circle_lower_bound`).

## §2 — an approximant uniformly within `m/2` of the limit vanishes inside the circle

If `g` is holomorphic on a neighbourhood of `closedBall z₀ r` with `‖g z − f z‖ < m/2` there, then
`‖g‖ > m/2` on the sphere while `‖g z₀‖ < m/2`. If `g` had no zero in `closedBall z₀ r`, then `1/g`
would be holomorphic there, and the maximum modulus principle on `ball z₀ r` would bound
`‖1/g z₀‖ ≤ 2/m`, contradicting `‖1/g z₀‖ > 2/m` (`approximant_vanishes`).

## §3 — the capstone

If `F n → f` locally uniformly on `U` along any filter, with `F n` eventually holomorphic on
`U`, then for every `ε > 0`, eventually `F n` has a zero in `ball z₀ ε`
(`zeros_of_the_limit_are_limits_of_zeros`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.ZerosOfALimitAreLimitsOfZeros

open Complex Filter Topology Set Metric

/-! ## §1 — an isolated zero sits inside a circle on which the limit is bounded away from zero -/

/-- **F — around a non-locally-trivial zero there are arbitrarily small circles inside `U` on which
the function does not vanish.** -/
theorem isolated_zero_circle {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hnt : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ closedBall z₀ r ⊆ U ∧ ∀ z ∈ sphere z₀ r, f z ≠ 0 := by
  have ha : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd h hnt
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ : ℝ := min δ (min η ε)
  have hρ : 0 < ρ := lt_min hδ (lt_min hη hε)
  refine ⟨ρ / 2, by positivity, ?_, ?_, ?_⟩
  · have : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · intro z hz
    apply hηU
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have : ρ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · intro z hz
    rw [mem_sphere] at hz
    have hd : dist z z₀ < δ := by
      have : ρ ≤ δ := min_le_left _ _
      linarith
    refine hδf hd ?_
    intro hzz
    rw [hzz, dist_self] at hz
    linarith

/-- **F — on the circle, `‖f‖` has a positive lower bound.** -/
theorem circle_lower_bound {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (sphere z₀ r)) (hne : ∀ z ∈ sphere z₀ r, f z ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ sphere z₀ r, m ≤ ‖f z‖ := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hc.norm
  exact ⟨‖f x‖, norm_pos_iff.mpr (hne x hx), fun z hz => hmin hz⟩

/-! ## §2 — an approximant uniformly within `m/2` of the limit vanishes inside the circle -/

/-- **F — an approximant uniformly within `m/2` of the limit on the closed disc vanishes in it.** -/
theorem approximant_vanishes {f g : ℂ → ℂ} {z₀ : ℂ} {r m : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r)) (h0 : f z₀ = 0)
    (hm : ∀ z ∈ sphere z₀ r, m ≤ ‖f z‖)
    (hclose : ∀ z ∈ closedBall z₀ r, ‖f z - g z‖ < m / 2) :
    ∃ z ∈ closedBall z₀ r, g z = 0 := by
  by_contra hcon
  push Not at hcon
  have hcl : closure (ball z₀ r) = closedBall z₀ r := closure_ball z₀ hr.ne'
  have hd : DiffContOnCl ℂ (fun z => (g z)⁻¹) (ball z₀ r) := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    exact hg.inv hcon
  have hz₀ : z₀ ∈ closedBall z₀ r := mem_closedBall_self hr.le
  have hcen : ‖g z₀‖ < m / 2 := by
    have := hclose z₀ hz₀
    rwa [h0, zero_sub, norm_neg] at this
  have hgpos : 0 < ‖g z₀‖ := norm_pos_iff.mpr (hcon z₀ hz₀)
  have hm2 : 0 < m / 2 := hgpos.trans hcen
  have hfront : ∀ z ∈ frontier (ball z₀ r), ‖(g z)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro z hz
    rw [frontier_ball z₀ hr.ne'] at hz
    have hzc : z ∈ closedBall z₀ r := sphere_subset_closedBall hz
    have h1 := hclose z hzc
    have h2 := hm z hz
    have h3 : ‖f z‖ ≤ ‖f z - g z‖ + ‖g z‖ := by
      have := norm_add_le (f z - g z) (g z)
      rwa [sub_add_cancel] at this
    have hgz : m / 2 < ‖g z‖ := by linarith
    rw [norm_inv]
    exact inv_anti₀ hm2 hgz.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfront
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hmax
  have : (m / 2)⁻¹ < ‖g z₀‖⁻¹ := inv_strictAnti₀ hgpos hcen
  linarith

/-! ## §3 — the capstone -/

/-- **F (capstone) — ZEROS OF A LIMIT ARE LIMITS OF ZEROS.** If holomorphic `F n` converge locally
uniformly on an open `U` to a holomorphic `f`, and `f` has a zero `z₀ ∈ U` near which it is not
identically zero, then for every `ε > 0`, eventually `F n` has a zero within `ε` of `z₀`. -/
theorem zeros_of_the_limit_are_limits_of_zeros {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ n in p, DifferentiableOn ℂ (F n) U) (hf : DifferentiableOn ℂ f U)
    (hlim : TendstoLocallyUniformlyOn F f p U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : f z₀ = 0)
    (hnt : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in p, ∃ z ∈ ball z₀ ε, F n z = 0 := by
  obtain ⟨r, hr, hrε, hsub, hne⟩ := isolated_zero_circle hU hf hz₀ hnt hε
  obtain ⟨m, hm, hmf⟩ := circle_lower_bound hr
    (hf.continuousOn.mono (sphere_subset_closedBall.trans hsub)) hne
  have hunif : TendstoUniformlyOn F f p (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hsub (isCompact_closedBall z₀ r)
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif (m / 2) (by positivity)
  filter_upwards [hF, hev] with n hFn hn
  obtain ⟨z, hz, hz0⟩ := approximant_vanishes hr (hFn.mono hsub) h0 hmf
    (fun z hz => by rw [← dist_eq_norm]; exact hn z hz)
  refine ⟨z, ?_, hz0⟩
  rw [mem_closedBall] at hz
  rw [mem_ball]
  linarith

/-! ## Axiom footprint -/

#print axioms isolated_zero_circle
#print axioms circle_lower_bound
#print axioms approximant_vanishes
#print axioms zeros_of_the_limit_are_limits_of_zeros

end RET.Convergence.ZerosOfALimitAreLimitsOfZeros
