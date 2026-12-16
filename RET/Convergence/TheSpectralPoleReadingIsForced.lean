/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpectralPoleReadingIsForced — the spectral pole reads a function of scale against the scale's
  characters, with the measure that moving along the ruler preserves; the characters are forced to be
  `x^w` and the measure `dx/x`, so the reading is forced to be the Mellin transform

## The ruler's characters

Along the ruler `u = log x`, a reading of scale that composes — reading at `x y` is reading at `x` times
reading at `y` — is a character of the ruler. Continuous and not vanishing at the bedrock scale `1`, it
is exponential on the ruler (`ruler_character_is_exp`, the complex form of the Cauchy rigidity of
`ScaleBridgeFormForced`), hence a power of scale:

  > `χ x = x^w` for `x > 0` (`the_scale_characters_are_powers`)

The rigidity is proved directly: near the bedrock the character has a window with non-zero integral (the
integral's derivative at `0` is `ψ 0 = 1`); the composition law writes the character as a quotient of
integrals, so it is differentiable with `ψ' = a ψ`; and `ψ · e^{−a u}` has derivative `0`.

## The ruler's measure

No point of the ruler is privileged, so the measure the spectral pole reads with is carried to itself by
every move along it, `x ↦ a x`. The measure `dx/x` is (`dx_over_x_is_ruler_invariant`); and a density
`ρ` carried to itself pointwise, `a · ρ (a x) = ρ x`, is `ρ x = ρ 1 / x` (`the_ruler_density_is_one_over_x`).

## The reading

With a forced character and the forced measure, the spectral pole's reading of `f` is `ρ 1 · mellin f w`
(`the_spectral_pole_reading_is_mellin`). Moving `f` along the ruler multiplies the reading by the
character (`the_reading_carries_moves_to_characters`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.TheSpectralPoleReadingIsForced

open Complex MeasureTheory Filter Topology

/-! ## §1 — the ruler's characters -/

/-- **F — A CONTINUOUS CHARACTER OF THE RULER IS EXPONENTIAL.** -/
theorem ruler_character_is_exp (ψ : ℝ → ℂ) (hc : Continuous ψ)
    (hmul : ∀ u v, ψ (u + v) = ψ u * ψ v) (h0 : ψ 0 = 1) :
    ∃ a : ℂ, ∀ u : ℝ, ψ u = Complex.exp (a * u) := by
  set F : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, ψ t with hFdef
  have hF : ∀ x, HasDerivAt F (ψ x) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  -- a window with non-zero integral
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℝ), F z ≠ 0 :=
    (hF 0).eventually_ne (by rw [h0]; exact one_ne_zero)
  have hpos : ∀ᶠ z in 𝓝[>] (0 : ℝ), F z ≠ 0 ∧ 0 < z :=
    (hne.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)).and self_mem_nhdsWithin
  obtain ⟨δ, hδF, hδ⟩ := hpos.exists
  set c := F δ
  -- the character as a quotient of integrals
  have key : ∀ u, ψ u * c = F (u + δ) - F u := by
    intro u
    have h1 : ψ u * c = ∫ t in (0 : ℝ)..δ, ψ (u + t) := by
      have e : (∫ t in (0 : ℝ)..δ, ψ u * ψ t) = ψ u * ∫ t in (0 : ℝ)..δ, ψ t :=
        intervalIntegral.integral_const_mul _ _
      simp only [c, hFdef]
      rw [← e]
      congr 1; funext t; rw [hmul]
    rw [h1, intervalIntegral.integral_comp_add_left (fun t => ψ t) u, add_zero]
    simp only [hFdef]
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hψ : ψ = fun u => (F (u + δ) - F u) / c := by
    funext u; rw [← key u]; field_simp
  set a : ℂ := (ψ δ - 1) / c
  have hd : ∀ u, HasDerivAt ψ (ψ u * a) u := by
    intro u
    have h := (((hF (u + δ)).comp_add_const u δ).sub (hF u)).div_const c
    have hfun : (fun x => ((fun x => F (x + δ)) - F) x / c) = ψ := by
      rw [hψ]; funext x; simp only [Pi.sub_apply]
    rw [hfun] at h
    convert h using 1
    simp only [a]
    rw [hmul]
    field_simp
  -- ψ · e^{−a u} is constant
  set g : ℝ → ℂ := fun u => ψ u * Complex.exp (-a * u)
  have hexp : ∀ u : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (-a * u)) (Complex.exp (-a * u) * (-a)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℝ) : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have h2 := (h1.const_mul (-a)).cexp
    simpa using h2
  have hg : ∀ u, HasDerivAt g 0 u := by
    intro u
    have h := (hd u).mul (hexp u)
    convert h using 1
    ring
  have hconst : ∀ u, g u = g 0 := fun u =>
    is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv) u 0
  refine ⟨a, fun u => ?_⟩
  have hu := hconst u
  simp only [g, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hu
  have hne' : Complex.exp (-a * u) ≠ 0 := Complex.exp_ne_zero _
  calc ψ u = ψ u * Complex.exp (-a * u) * Complex.exp (a * u) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = Complex.exp (a * u) := by rw [hu, one_mul]

/-- **F — THE SCALE CHARACTERS ARE POWERS.** A reading of scale that composes, is continuous on the scales,
and does not vanish at the bedrock scale `1` is `x ↦ x^w`. -/
theorem the_scale_characters_are_powers (χ : ℝ → ℂ) (hc : ContinuousOn χ (Set.Ioi 0))
    (hmul : ∀ x y : ℝ, 0 < x → 0 < y → χ (x * y) = χ x * χ y) (h1 : χ 1 ≠ 0) :
    ∃ w : ℂ, ∀ x : ℝ, 0 < x → χ x = (x : ℂ) ^ w := by
  set ψ : ℝ → ℂ := fun u => χ (Real.exp u)
  have hψc : Continuous ψ :=
    hc.comp_continuous Real.continuous_exp fun u => Real.exp_pos u
  have hψm : ∀ u v, ψ (u + v) = ψ u * ψ v := by
    intro u v; simp only [ψ]; rw [Real.exp_add]; exact hmul _ _ (Real.exp_pos u) (Real.exp_pos v)
  have hχ1 : χ 1 = 1 := by
    have h := hmul 1 1 one_pos one_pos
    rw [mul_one] at h
    have : χ 1 * (χ 1 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h1
    · linear_combination h'
  have hψ0 : ψ 0 = 1 := by simp only [ψ, Real.exp_zero]; exact hχ1
  obtain ⟨a, ha⟩ := ruler_character_is_exp ψ hψc hψm hψ0
  refine ⟨a, fun x hx => ?_⟩
  have hx' : χ x = ψ (Real.log x) := by simp only [ψ]; rw [Real.exp_log hx]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [hx', ha, Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, mul_comm]

/-! ## §2 — the ruler's measure -/

/-- **F — `dx/x` is carried to itself by every move along the ruler.** -/
theorem dx_over_x_is_ruler_invariant (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), f (a * x) / x) = ∫ x in Set.Ioi (0 : ℝ), f x / x := by
  have h := mellin_comp_mul_left f 0 ha
  rw [neg_zero, Complex.cpow_zero, one_smul] at h
  have hm : ∀ g : ℝ → ℂ, mellin g 0 = ∫ x in Set.Ioi (0 : ℝ), g x / x := by
    intro g
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
    rw [smul_eq_mul, zero_sub, Complex.cpow_neg_one, div_eq_inv_mul]
  rw [← hm, ← hm]
  exact h

/-- **F — a density carried to itself by every move along the ruler is `ρ 1 / x`.** -/
theorem the_ruler_density_is_one_over_x (ρ : ℝ → ℝ)
    (h : ∀ a x : ℝ, 0 < a → 0 < x → a * ρ (a * x) = ρ x) :
    ∀ x : ℝ, 0 < x → ρ x = ρ 1 / x := by
  intro x hx
  have := h x 1 hx one_pos
  rw [mul_one] at this
  field_simp
  linarith

/-- **F — and `1/x` is such a density.** -/
theorem one_over_x_is_ruler_invariant (C : ℝ) :
    ∀ a x : ℝ, 0 < a → 0 < x → a * (C / (a * x)) = C / x := by
  intro a x ha hx
  field_simp

/-! ## §3 — the reading -/

/-- **F — THE SPECTRAL POLE'S READING IS THE MELLIN TRANSFORM.** Read against a forced character with the
forced measure, the reading of `f` is `ρ 1 · mellin f w`. -/
theorem the_spectral_pole_reading_is_mellin (f : ℝ → ℂ) (χ : ℝ → ℂ) (hc : ContinuousOn χ (Set.Ioi 0))
    (hmul : ∀ x y : ℝ, 0 < x → 0 < y → χ (x * y) = χ x * χ y) (h1 : χ 1 ≠ 0) (ρ : ℝ → ℝ)
    (hρ : ∀ a x : ℝ, 0 < a → 0 < x → a * ρ (a * x) = ρ x) :
    ∃ w : ℂ, (∫ x in Set.Ioi (0 : ℝ), f x * χ x * (ρ x : ℂ)) = (ρ 1 : ℂ) * mellin f w := by
  obtain ⟨w, hw⟩ := the_scale_characters_are_powers χ hc hmul h1
  refine ⟨w, ?_⟩
  have hρx := the_ruler_density_is_one_over_x ρ hρ
  unfold mellin
  have e : (∫ t in Set.Ioi (0 : ℝ), (ρ 1 : ℂ) * ((t : ℂ) ^ (w - 1) • f t))
      = (ρ 1 : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • f t := integral_const_mul _ _
  rw [← e]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  rw [hw x hx, hρx x hx, smul_eq_mul, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  push_cast
  field_simp

/-- **F — the reading carries moves along the ruler to multiplication by the character.** -/
theorem the_reading_carries_moves_to_characters (f : ℝ → ℂ) (w : ℂ) {a : ℝ} (ha : 0 < a) :
    mellin (fun x => f (a * x)) w = (a : ℂ) ^ (-w) • mellin f w :=
  mellin_comp_mul_left f w ha

/-! ## Axiom footprint -/

#print axioms ruler_character_is_exp
#print axioms the_scale_characters_are_powers
#print axioms dx_over_x_is_ruler_invariant
#print axioms the_ruler_density_is_one_over_x
#print axioms one_over_x_is_ruler_invariant
#print axioms the_spectral_pole_reading_is_mellin
#print axioms the_reading_carries_moves_to_characters

end RET.Convergence.TheSpectralPoleReadingIsForced
